# sml-schema build
MLTON      ?= mlton
BIN        := bin
LIBDIR     := lib/github.com/sjqtentacles/sml-schema
VENDOR_J   := lib/github.com/sjqtentacles/sml-json
VENDOR_R   := lib/github.com/sjqtentacles/sml-rederiv
TEST_MLB   := test/sources.mlb
SRCS       := $(wildcard $(LIBDIR)/*.sml $(LIBDIR)/*.sig) \
              $(wildcard $(VENDOR_J)/src/*.sml $(VENDOR_J)/src/*.sig $(VENDOR_J)/src/*.mlb) \
              $(wildcard $(VENDOR_J)/lib/github.com/sjqtentacles/sml-parsec/*.sml $(VENDOR_J)/lib/github.com/sjqtentacles/sml-parsec/*.sig $(VENDOR_J)/lib/github.com/sjqtentacles/sml-parsec/*.mlb) \
              $(wildcard $(VENDOR_R)/lib/github.com/sjqtentacles/sml-rederiv/*.sml $(VENDOR_R)/lib/github.com/sjqtentacles/sml-rederiv/*.sig $(VENDOR_R)/lib/github.com/sjqtentacles/sml-rederiv/*.mlb) \
              $(wildcard test/*.sml) $(TEST_MLB) $(LIBDIR)/sources.mlb

.PHONY: all test poly test-poly all-tests clean

all: $(BIN)/test-mlton

$(BIN)/test-mlton: $(SRCS) | $(BIN)
	$(MLTON) -output $@ $(TEST_MLB)

test: $(BIN)/test-mlton
	$(BIN)/test-mlton

poly: $(BIN)/test-poly

$(BIN)/test-poly: $(SRCS) tools/polybuild | $(BIN)
	sh tools/polybuild -o $@ $(TEST_MLB)

test-poly: $(BIN)/test-poly
	$(BIN)/test-poly

all-tests: test test-poly

$(BIN):
	mkdir -p $(BIN)

clean:
	rm -rf $(BIN)
