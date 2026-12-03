.PHONY: all clean

FSTAR_EXE ?= ../../tools/run-fstar.sh
CACHE_DIR ?= _cache

FSTAR_OPTIONS := --cache_checked_modules --cache_dir $(CACHE_DIR) \
                 --already_cached 'Prims,FStar,Pulse.Nolib,Pulse.Class,Pulse.Lib,PulseCore' \
                 --include $(CACHE_DIR)

# ObjectFacts, ShapeHierarchy and DeepHierarchy use the Pulse.Lib.CSharp support
# library (CA.alloc, CA.write), so they need the library on the include path; the
# others do not.
LIB_OPTIONS := --include ../../pulse --include ../../pulse/_cache

all: $(CACHE_DIR)/PulseFacts.fst.checked $(CACHE_DIR)/StructFacts.fst.checked \
     $(CACHE_DIR)/ObjectFacts.fst.checked $(CACHE_DIR)/InheritanceFacts.fst.checked \
     $(CACHE_DIR)/ShapeHierarchy.fst.checked $(CACHE_DIR)/DeepHierarchy.fst.checked \
     $(CACHE_DIR)/RecursiveFacts.fst.checked $(CACHE_DIR)/UserSpecFacts.fst.checked \
     $(CACHE_DIR)/SegmentFacts.fst.checked $(CACHE_DIR)/ConversionFacts.fst.checked \
     $(CACHE_DIR)/MatchFacts.fst.checked \
     $(CACHE_DIR)/GenericFacts.fst.checked $(CACHE_DIR)/StringFacts.fst.checked \
     $(CACHE_DIR)/GenericClassFacts.fst.checked $(CACHE_DIR)/CursorFacts.fst.checked \
     $(CACHE_DIR)/TreeCursorFacts.fst.checked $(CACHE_DIR)/NullFacts.fst.checked \
     $(CACHE_DIR)/SliceFacts.fst.checked $(CACHE_DIR)/ExceptionFacts.fst.checked \
     $(CACHE_DIR)/InterfaceCastFacts.fst.checked $(CACHE_DIR)/InterfaceViewFacts.fst.checked \
     $(CACHE_DIR)/ComparerFacts.fst.checked \
     $(CACHE_DIR)/GenericDispatchFacts.fst.checked \
     $(CACHE_DIR)/GenericDefaultDispatchFacts.fst.checked \
     $(CACHE_DIR)/GenericBorrowedDispatchFacts.fst.checked \
     $(CACHE_DIR)/GenericRecursiveDispatchFacts.fst.checked \
     $(CACHE_DIR)/GenericExceptionDispatchFacts.fst.checked \
     $(CACHE_DIR)/GenericIteratorDispatchFacts.fst.checked \
     $(CACHE_DIR)/DispatchDomainFacts.fst.checked \
     $(CACHE_DIR)/OpenWorldCastFacts.fst.checked \
     $(CACHE_DIR)/LentWindowFacts.fst.checked \
     $(CACHE_DIR)/LentReturnFacts.fst.checked \
     $(CACHE_DIR)/VirtualLendFacts.fst.checked \
     $(CACHE_DIR)/DivergenceFacts.fst.checked \
     $(CACHE_DIR)/OwnedCastFacts.fst.checked \
     $(CACHE_DIR)/OwnedCastFull.fst.checked \
     $(CACHE_DIR)/DivergenceControl.rejected

$(CACHE_DIR)/GenericDispatchFacts.fst.checked: GenericDispatchFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) GenericDispatchFacts.fst

$(CACHE_DIR)/GenericDefaultDispatchFacts.fst.checked: GenericDefaultDispatchFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) GenericDefaultDispatchFacts.fst

$(CACHE_DIR)/GenericBorrowedDispatchFacts.fst.checked: GenericBorrowedDispatchFacts.fst $(CACHE_DIR)/GenericDispatchFacts.fst.checked
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) GenericBorrowedDispatchFacts.fst

$(CACHE_DIR)/GenericRecursiveDispatchFacts.fst.checked: GenericRecursiveDispatchFacts.fst $(CACHE_DIR)/GenericBorrowedDispatchFacts.fst.checked $(CACHE_DIR)/GenericClassFacts.fst.checked
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) GenericRecursiveDispatchFacts.fst

$(CACHE_DIR)/GenericExceptionDispatchFacts.fst.checked: GenericExceptionDispatchFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) GenericExceptionDispatchFacts.fst

$(CACHE_DIR)/GenericIteratorDispatchFacts.fst.checked: GenericIteratorDispatchFacts.fst $(CACHE_DIR)/GenericBorrowedDispatchFacts.fst.checked
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) GenericIteratorDispatchFacts.fst

$(CACHE_DIR)/DispatchDomainFacts.fst.checked: DispatchDomainFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) DispatchDomainFacts.fst

$(CACHE_DIR)/OpenWorldCastFacts.fst.checked: OpenWorldCastFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) OpenWorldCastFacts.fst

$(CACHE_DIR)/LentWindowFacts.fst.checked: LentWindowFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) LentWindowFacts.fst

$(CACHE_DIR)/LentReturnFacts.fst.checked: LentReturnFacts.fst $(CACHE_DIR)/GenericBorrowedDispatchFacts.fst.checked
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) LentReturnFacts.fst

$(CACHE_DIR)/ComparerFacts.fst.checked: ComparerFacts.fst ../../pulse/_cache/Pulse.Lib.CSharp.Order.fsti.checked
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) ComparerFacts.fst

$(CACHE_DIR)/InterfaceCastFacts.fst.checked: InterfaceCastFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) InterfaceCastFacts.fst

$(CACHE_DIR)/InterfaceViewFacts.fst.checked: InterfaceViewFacts.fst ../../pulse/_cache/Pulse.Lib.CSharp.Enumerable.Source.fst.checked
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) InterfaceViewFacts.fst

$(CACHE_DIR)/PulseFacts.fst.checked: PulseFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) PulseFacts.fst

$(CACHE_DIR)/ExceptionFacts.fst.checked: ExceptionFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) ExceptionFacts.fst

$(CACHE_DIR)/StructFacts.fst.checked: StructFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) StructFacts.fst

$(CACHE_DIR)/ObjectFacts.fst.checked: ObjectFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) ObjectFacts.fst

$(CACHE_DIR)/InheritanceFacts.fst.checked: InheritanceFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) InheritanceFacts.fst

$(CACHE_DIR)/ShapeHierarchy.fst.checked: ShapeHierarchy.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) ShapeHierarchy.fst

$(CACHE_DIR)/DeepHierarchy.fst.checked: DeepHierarchy.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) DeepHierarchy.fst

$(CACHE_DIR)/RecursiveFacts.fst.checked: RecursiveFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) RecursiveFacts.fst

$(CACHE_DIR)/MatchFacts.fst.checked: MatchFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) MatchFacts.fst

$(CACHE_DIR)/ConversionFacts.fst.checked: ConversionFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) ConversionFacts.fst

$(CACHE_DIR)/SegmentFacts.fst.checked: SegmentFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) SegmentFacts.fst

$(CACHE_DIR)/NullFacts.fst.checked: NullFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) NullFacts.fst

$(CACHE_DIR)/SliceFacts.fst.checked: SliceFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) SliceFacts.fst

$(CACHE_DIR)/UserSpecFacts.fst.checked: UserSpecFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) UserSpecFacts.fst

$(CACHE_DIR)/GenericFacts.fst.checked: GenericFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) GenericFacts.fst

$(CACHE_DIR)/GenericClassFacts.fst.checked: GenericClassFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) GenericClassFacts.fst

$(CACHE_DIR)/StringFacts.fst.checked: StringFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) StringFacts.fst

$(CACHE_DIR)/CursorFacts.fst.checked: CursorFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) CursorFacts.fst

$(CACHE_DIR)/TreeCursorFacts.fst.checked: TreeCursorFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) TreeCursorFacts.fst

$(CACHE_DIR)/DivergenceFacts.fst.checked: DivergenceFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) DivergenceFacts.fst

# Expected to fail: a total fn may not call stt_div code.
$(CACHE_DIR)/OwnedCastFacts.fst.checked: OwnedCastFacts.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) OwnedCastFacts.fst

$(CACHE_DIR)/OwnedCastFull.fst.checked: OwnedCastFull.fst
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) OwnedCastFull.fst

$(CACHE_DIR)/DivergenceControl.rejected: DivergenceControl.fst
	@mkdir -p $(CACHE_DIR)
	@if $(FSTAR_EXE) $(FSTAR_OPTIONS) DivergenceControl.fst > $@.log 2>&1; then \
	  echo "DivergenceControl.fst verified, but must be rejected"; exit 1; fi
	@grep -q "Cannot compose computations in this divergent block" $@.log || \
	  { cat $@.log; exit 1; }
	@touch $@

clean:
	rm -rf $(CACHE_DIR)

$(CACHE_DIR)/VirtualLendFacts.fst.checked: VirtualLendFacts.fst ../../pulse/_cache/Pulse.Lib.CSharp.Assumptions.fsti.checked
	@mkdir -p $(CACHE_DIR)
	$(FSTAR_EXE) $(FSTAR_OPTIONS) $(LIB_OPTIONS) VirtualLendFacts.fst
