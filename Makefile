# Source and target directories.  Overview/ was removed in bc8a745; listing a
# directory that no longer exists made `find` error on every make invocation.
SRC_DIRS := FPCourse

# The cover's @GIT_COMMIT@ token is substituted by the stamp preprocessor
# (scripts/stamp_commit.py, registered in book.toml), so every build mdBook
# runs -- `mdbook serve` rebuilds included -- gets it right without help from
# this Makefile.  Set BOOK_COMMIT to override what it stamps.

# Find all source files recursively across all source directories
SRC_FILES := $(shell find $(SRC_DIRS) -type f -name '*.lean')
# Derive corresponding output files with .md extension under src/
BUILD_FILES := $(patsubst %.lean,src/%.md,$(SRC_FILES))

# Hand-authored chapters -- like the Sets library-proof and tactic-mode
# supplements -- have no .lean source at all; the .md itself IS the page,
# not a draft sitting next to a .lean (a case that does occur, e.g. an old
# E13_AffineSpace.md alongside the current E13_AffineSpace.lean -- that .md
# is not a page source and must NOT be copied over the converter's output).
HANDWRITTEN_MD := $(shell find $(SRC_DIRS) -type f -name '*.md' | while read -r f; do [ -f "$${f%.md}.lean" ] || echo "$$f"; done)
MD_BUILD_FILES := $(patsubst %.md,src/%.md,$(HANDWRITTEN_MD))

# Default target: convert all .lean files to .md, copy hand-authored .md
# chapters alongside them, then build the book. Does NOT prune orphaned .md
# files under src/ -- that is a separate, manual step (`make prune`), since
# it deletes tracked files.
#
# book/ itself IS the live site now: the Pages deploy workflow
# (.github/workflows/*.yml) no longer builds anything, it just publishes
# whatever book/ was last committed. So after running `all`, `git add book/`
# and commit -- there is no CI step left to catch a forgotten rebuild.
all: $(BUILD_FILES) $(MD_BUILD_FILES)
	mdbook clean
	mdbook build
	@$(MAKE) --no-print-directory canvas

# Rule: .lean → src/%.md.  The converter is a prerequisite too: it decides the
# markup around every page (the closing "Report an issue" box, for one), so a
# change to it has to re-run over sources that are themselves unchanged.
$(BUILD_FILES): src/%.md: %.lean scripts/convert.py
	@mkdir -p $(dir $@)
	echo "Converting $< into $@"
	python3 scripts/convert.py $< $@

# Rule: hand-authored %.md → src/%.md, verbatim.
$(MD_BUILD_FILES): src/%.md: %.md
	@mkdir -p $(dir $@)
	echo "Copying $< into $@"
	cp $< $@

# Convert only (no mdbook build, no prune)
convert: $(BUILD_FILES) $(MD_BUILD_FILES)

# Delete generated .md files whose .lean or hand-authored .md source is gone.
# Manual only -- run this yourself when you want orphans gone; `all`/`convert`
# leave them in place. Renaming a source leaves its old output behind, and
# since the generated files are tracked, the orphan keeps getting built
# locally: E00_familiarity.lean became E00_Types.lean, but
# src/.../E00_familiarity.md survived as a title-only page and SUMMARY.md
# went on linking it, so the Familiarization entry rendered blank in a local
# build. A source counts whether it is a .lean or a hand-authored .md at the
# same path (e.g. the Sets library-proof and tactic-mode supplements).
prune:
	@find $(GENERATED_MD) -type f -name '*.md' 2>/dev/null | while read -r md; do \
	  src="$${md#src/}"; lean="$${src%.md}.lean"; \
	  if [ ! -f "$$lean" ] && [ ! -f "$$src" ]; then echo "Pruning orphaned $$md"; rm -f "$$md"; fi; \
	done

# Build the book (assumes convert has been run). Cleans book/ first: mdBook
# does not delete output files for chapters that no longer exist, and since
# book/ is now committed and reused across builds (not a fresh checkout every
# time, the way CI used to work), a removed or renamed chapter would
# otherwise leave its old, unlinked HTML page committed and published
# forever.
build:
	mdbook clean
	mdbook build

# Regenerate the Slack copy-paste page from the Slack text
slack:
	@python3 scripts/make_slack_html.py

# Regenerate the link-preview image from the built cover
og: build
	@python3 scripts/make_og_card.py

# Serve the Slack copy-paste page locally.  It is deliberately not part of the
# book -- it is working material, not course material -- so it is served on its
# own port.  Open the forwarded address, select the content, copy, paste into
# Slack: the tables and the clickable source numbers both survive.
slack-serve: slack
	@echo "Open http://localhost:8080/lean4-fall-2026-slack.html (see the PORTS panel)"
	@python3 -m http.server 8080 --bind 0.0.0.0

# Accessibility gate over the built book.  Pages authored here must pass
# WCAG 2.1 AA and Section 508; mdBook's own pages are reported but do not fail
# the build, since their violations come from the upstream theme.  Needs
# playwright: pip install playwright && python3 -m playwright install --with-deps chromium
a11y: build
	@python3 scripts/a11y_check.py book

# Regenerate the Canvas-pasteable exports from SYLLABUS.md
canvas:
	@python3 scripts/canvas_export.py

# Serve locally with live reload
serve:
	mdbook serve -n 0.0.0.0

# Directories under src/ that are generated from Lean sources, and so are the
# only ones safe to delete.  Derived from SRC_DIRS rather than written out, so
# the two cannot drift apart: a hardcoded src/Overview here would have deleted
# a tracked file whose .lean source no longer exists.
GENERATED_MD := $(addprefix src/,$(SRC_DIRS))

# Clean generated markdown (but keep src/SUMMARY.md and src/introduction.md)
clean-md:
	rm -rf $(GENERATED_MD)

# Clean everything including the built book
clean:
	rm -rf $(GENERATED_MD) book/

.PHONY: all convert prune build a11y og slack slack-serve canvas serve clean-md clean
