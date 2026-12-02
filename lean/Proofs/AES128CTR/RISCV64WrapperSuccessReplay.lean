import Proofs.AES128CTR.RISCV64WrapperRejectReplay
import Proofs.AES128CTR.RISCV64WrapperSuccess
import Proofs.AES128CTR.RISCV64ExpandReplay
import Proofs.AES128CTR.RISCV64CtrXorReplay

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg Access)
open Crypto.Poly1305.RISCV64 (PublicFlow savedBase)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.Reference (AES128Key aes128Expand)
open Crypto.ChaCha20 (atByte)

set_option maxRecDepth 8192 in
theorem wrapper_success_fragments_checked :
    checkFragment .wrapper 0x58 (wrapperExpandArguments ++ [wrapperExpandCall]) = true ∧
    checkFragment .wrapper 0x60 (wrapperHeaderCode ++ wrapperXorArguments ++ [wrapperXorCall]) = true ∧
    checkFragment .wrapper 0x80 [wrapperSuccessStatus] = true := by
  decide +kernel

private theorem wrapper_expand_data (s : CPU) : DataGrants (wrapperExpandArguments ++ [wrapperExpandCall]) s :=
  ⟨rfl, rfl, rfl, True.intro⟩

private theorem wrapper_status_data (s : CPU) : DataGrants [wrapperSuccessStatus] s := ⟨rfl, True.intro⟩

private theorem expand_entry_code (s : CPU) : runDecoded (wrapperExpandArguments ++ [wrapperExpandCall]) s = wrapperExpandEntry s := by
  rw [run_append]
  rfl

private theorem xor_entry_code (s : CPU) : runDecoded (wrapperHeaderCode ++ wrapperXorArguments ++ [wrapperXorCall]) s = wrapperSetupCall s := by
  rw [run_append, run_append]
  rfl

def wrapperSuccessEvents (s : CPU) : List (List Access) :=
  (((((wrapperGuardEvents s ++ observations (wrapperExpandArguments ++ [wrapperExpandCall]) (wrapperGuard s)) ++
    expandEvents (wrapperExpandEntry (wrapperGuard s))) ++
    observations (wrapperHeaderCode ++ wrapperXorArguments ++ [wrapperXorCall]) (wrapperExpanded s)) ++
    ctrXorEvents (wrapperReady s)) ++ observations [wrapperSuccessStatus] (wrapperXorOutput s)) ++
    observations (wrapperLeaveCode.map Op.core) (wrapperSuccessReady s)

structure WrapperCalleeRuns (base : BitVec 64) (s : CPU) (expandBudget xorBudget : Nat) : Prop where
  expand :
    let ready := wrapperExpandEntry (wrapperGuard s)
    (∀ events, CtrNativeRun base s events ready → CtrCodeLoaded base ready.mem → CodeExecutable base ready →
      CtrNativeRun base ready (expandEvents ready) (wrapperExpanded s) ∧ (expandEvents ready).length ≤ expandBudget)
  xor :
    ∀ events, CtrNativeRun base s events (wrapperReady s) → CtrCodeLoaded base (wrapperReady s).mem → CodeExecutable base (wrapperReady s) →
      CtrNativeRun base (wrapperReady s) (ctrXorEvents (wrapperReady s)) (wrapperXorOutput s) ∧ (ctrXorEvents (wrapperReady s)).length ≤ xorBudget
  xorReturn : (wrapperXorOutput s).pc = wrapperPC base 0x80
  xorStack : (wrapperXorOutput s).reg 2#5 = wrapperStack s

attribute [local irreducible] wrapperExpanded wrapperReady wrapperXorOutput wrapperSuccessReady wrapperGuard

set_option maxRecDepth 8192 in
theorem wrapper_success_observed (base : BitVec 64) (s : CPU) (key : AES128Key) (input : ByteArray)
    {inputExtent outputExtent : Nat} (regions : WrapperEntryRegions s inputExtent outputExtent)
    (pc : s.pc = wrapperPC base 0) (aligned : base.toNat % 2 = 0) (link : (s.reg 1#5).toNat % 2 = 0)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (length : input.size = (wrapperInputCount s).toNat)
    (encodedKey : ∀ i : Fin 16, s.mem.read8 (atByte (s.reg 10#5) i.val) = key[i].toBitVec)
    (encodedInput : ∀ (i : Nat) (h : i < input.size), s.mem.read8 (atByte (wrapperSource s) i) = input[i].toBitVec)
    (access : WrapperSuccessAccess s key) (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s)
    (headerData : ∀ events, CtrNativeRun base s events (wrapperExpanded s) →
      DataGrants (wrapperHeaderCode ++ wrapperXorArguments ++ [wrapperXorCall]) (wrapperExpanded s))
    {expandBudget xorBudget : Nat} (calls : WrapperCalleeRuns base s expandBudget xorBudget) :
    CtrNativeRun base s (wrapperSuccessEvents s) (executeCtrSuccess s) ∧
      (wrapperSuccessEvents s).length ≤ 55 + expandBudget + xorBudget ∧
      WrapperSuccessResult s (executeCtrSuccess s) key input := by
  obtain ⟨guarded, frontSize⟩ := wrapper_guard_observed base s regions pc code entry
  have pass : (wrapperGuard s).pc = wrapperPC base 0x58 := by
    rw [(wrapper_guard_effect base s pc (wrapper_header_read_of_regions regions)).2, if_neg (Nat.not_lt_of_le room)]
  have frontLength : (wrapperGuardEvents s).length = 25 := by
    rw [frontSize, if_neg (show ¬ (wrapperOutputCapacity s).toNat < 24 by omega)]
  have expandedCall := fragment_observed wrapper_success_fragments_checked.1
    (pass.trans (wrapper_at base 0x58)) (guarded.keeps_code code) (guarded.keeps_exec entry) (wrapper_expand_data _)
  rw [expand_entry_code] at expandedCall
  have expandReady := guarded.append expandedCall
  obtain ⟨expandRun, expandSize⟩ := calls.expand _ expandReady (expandReady.keeps_code code) (expandReady.keeps_exec entry)
  have expanded := expandReady.append expandRun
  have expandEffect := wrapper_expand_effect base s key pc aligned room access.setup.expand encodedKey
  have xorCall := fragment_observed wrapper_success_fragments_checked.2.1
    (expandEffect.pc.trans (wrapper_at base 0x60)) (expanded.keeps_code code) (expanded.keeps_exec entry) (headerData _ expanded)
  rw [xor_entry_code] at xorCall
  have called : CtrNativeRun base (wrapperExpanded s) (observations (wrapperHeaderCode ++ wrapperXorArguments ++ [wrapperXorCall]) (wrapperExpanded s)) (wrapperReady s) := by
    simpa only [wrapperReady] using xorCall
  have xorReady := expanded.append called
  obtain ⟨xorRun, xorSize⟩ := calls.xor _ xorReady (xorReady.keeps_code code) (xorReady.keeps_exec entry)
  have encrypted := xorReady.append xorRun
  have setStatus := fragment_observed wrapper_success_fragments_checked.2.2
    (calls.xorReturn.trans (wrapper_at base 0x80)) (encrypted.keeps_code code) (encrypted.keeps_exec entry)
    (wrapper_status_data _)
  let ready := wrapperSuccessReady s
  have readyShape : ready = ((wrapperXorOutput s).advance 2).put 10#5 0#64 := by
    simp only [ready, wrapperSuccessReady, wrapper_status_effect]
  have statusStep : CtrNativeRun base (wrapperXorOutput s) (observations [wrapperSuccessStatus] (wrapperXorOutput s)) ready := by
    simpa only [ready, wrapperSuccessReady, runDecoded, List.foldl_cons, List.foldl_nil] using setStatus
  have readyStack : ready.reg 2#5 = wrapperStack s := by
    rw [readyShape, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, calls.xorStack]
    rfl
  have readyPC : ready.pc = wrapperPC base 0x82 := by
    rw [readyShape, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, calls.xorReturn, wrapper_pc_plus]
  have prepared := encrypted.append statusStep
  have data := wrapper_epilogue_data_of_reads regions readyStack prepared.keeps_read
  have returned := fragment_observed wrapper_fragments_checked.2.2.2.2
    (readyPC.trans (wrapper_at base 0x82)) (prepared.keeps_code code) (prepared.keeps_exec entry) data
  rw [run_core] at returned
  have finish : CtrNativeRun base ready (observations (wrapperLeaveCode.map Op.core) ready) (executeCtrSuccess s) := returned
  refine ⟨prepared.append finish, ?_, wrapper_success_effect base s key input pc aligned link room length encodedKey encodedInput access⟩
  simp only [wrapperSuccessEvents, List.length_append, frontLength, observations_length, List.length_singleton,
    show (wrapperExpandArguments ++ [wrapperExpandCall]).length = 3 by rfl,
    show (wrapperHeaderCode ++ wrapperXorArguments ++ [wrapperXorCall]).length = 11 by rfl,
    show (wrapperLeaveCode.map Op.core).length = 15 by decide +kernel]
  omega

structure WrapperExpandCallLayout (base : BitVec 64) (s call : CPU) : Prop where
  pc : call.pc = expandPC base 0
  stack : call.reg 2#5 = wrapperStack s
  key : call.reg 10#5 = s.reg 10#5
  schedule : call.reg 11#5 = wrapperStack s
  memory : call.mem = wrapperSavedMemory s

set_option maxRecDepth 8192 in
theorem wrapper_expand_call_layout (base : BitVec 64) (s : CPU)
    (pc : s.pc = wrapperPC base 0) (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (header : WrapperHeaderRead s) :
    WrapperExpandCallLayout base s (wrapperExpandEntry (wrapperGuard s)) := by
  obtain ⟨guard, branch⟩ := wrapper_guard_effect base s pc header
  have pass : (wrapperGuard s).pc = wrapperPC base 0x58 := by rw [branch, if_neg (Nat.not_lt_of_le room)]
  have args := wrapper_expand_call_effect base (wrapperGuard s) pass
  generalize wrapperExpandEntry (wrapperGuard s) = call at args ⊢
  refine ⟨congrArg CPU.pc args, ?_, ?_, ?_, ?_⟩
  · rw [args]
    simpa (config := {decide := true}) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put] using guard.stack
  · rw [args]
    simpa (config := {decide := true}) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put] using guard.key
  · rw [args]
    simpa (config := {decide := true}) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put] using guard.stack
  · rw [args]; exact guard.memory

theorem wrapper_expand_key_bytes (base : BitVec 64) (s call : CPU) (key : AES128Key)
    (layout : WrapperExpandCallLayout base s call)
    (keyOutsideSaved : ∀ i : Fin 16, 104 ≤ (atByte (s.reg 10#5) i.val - savedBase s).toNat)
    (encoded : ∀ i : Fin 16, s.mem.read8 (atByte (s.reg 10#5) i.val) = key[i].toBitVec) :
    ∀ i : Fin 16, call.mem.read8 (call.reg 10#5 + BitVec.ofNat 64 i.val) = key[i].toBitVec := by
  intro i
  rw [layout.key, layout.memory]
  exact (read8_of_cell _ (writeWords_outside _ _ _ _ _ (keyOutsideSaved i))).trans (encoded i)

set_option maxRecDepth 8192 in
private theorem wrapper_xor_return_layout (base : BitVec 64) (s : CPU) (key : AES128Key) (input : ByteArray)
    (aligned : base.toNat % 2 = 0) (length : input.size = (wrapperInputCount s).toNat)
    (encoded : ∀ i (h : i < input.size), s.mem.read8 (atByte (wrapperSource s) i) = input[i].toBitVec)
    (access : WrapperSuccessAccess s key) (ready : WrapperReadyResult base s (wrapperReady s) key) :
    (wrapperXorOutput s).pc = wrapperPC base 0x80 ∧ (wrapperXorOutput s).reg 2#5 = wrapperStack s := by
  have inputBytes (i : Nat) (h : i < input.size) :
      (wrapperReady s).mem.read8 (atByte ((wrapperReady s).reg 12#5) i) = input[i].toBitVec := by
    rw [ready.source]
    obtain ⟨outside, saved⟩ := access.sourceOutside i (by rwa [← length])
    exact (read8_of_cell _ ((ready.frame _ outside).trans (writeWords_outside _ _ _ _ _ saved))).trans (encoded i h)
  have link : ((wrapperReady s).reg 1#5).toNat % 2 = 0 := by
    rw [ready.link]
    exact wrapper_pc_even base _ aligned (by decide)
  have effect := ctr_xor_leaf_effect base (wrapperReady s) (aes128Expand key) input ready.pc aligned link
    (length.trans (congrArg BitVec.toNat ready.count).symm) inputBytes access.helper
  unfold wrapperXorOutput
  exact ⟨effect.link.trans ready.link, effect.stack.trans ready.stack⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem wrapper_success_public_trace (base : BitVec 64) {s t : CPU} (same : WrapperPublic s t)
    (pc : s.pc = wrapperPC base 0) (aligned : base.toNat % 2 = 0)
    (room : 24 + (wrapperInputCount s).toNat ≤ (wrapperOutputCapacity s).toNat)
    (keyS keyT : AES128Key) (inputS inputT : ByteArray)
    (lengthS : inputS.size = (wrapperInputCount s).toNat) (lengthT : inputT.size = (wrapperInputCount t).toNat)
    (keyBytesS : ∀ i : Fin 16, s.mem.read8 (atByte (s.reg 10#5) i.val) = keyS[i].toBitVec)
    (keyBytesT : ∀ i : Fin 16, t.mem.read8 (atByte (t.reg 10#5) i.val) = keyT[i].toBitVec)
    (inputBytesS : ∀ i (h : i < inputS.size), s.mem.read8 (atByte (wrapperSource s) i) = inputS[i].toBitVec)
    (inputBytesT : ∀ i (h : i < inputT.size), t.mem.read8 (atByte (wrapperSource t) i) = inputT[i].toBitVec)
    (a : WrapperSuccessAccess s keyS) (b : WrapperSuccessAccess t keyT) :
    wrapperSuccessEvents s = wrapperSuccessEvents t := by
  have headerS := a.setup.expand.header
  have headerT := b.setup.expand.header
  have guards := wrapper_guard_public_trace base same pc headerS headerT
  have pcT := same.regs.pc.symm.trans pc
  have roomT : 24 + (wrapperInputCount t).toNat ≤ (wrapperOutputCapacity t).toNat := by rwa [← same.count, ← same.capacity]
  have stack := wrapper_stack_public same
  have key := same.regs.regs 10#5 (by simp [wrapperPublicRegisters])
  obtain ⟨stateS, branchS⟩ := wrapper_guard_effect base s pc headerS
  obtain ⟨stateT, branchT⟩ := wrapper_guard_effect base t pcT headerT
  have passed : PublicFlow [0#5, 2#5, 9#5] (wrapperGuard s) (wrapperGuard t) := by
    refine ⟨by rw [branchS, branchT, if_neg (Nat.not_lt_of_le room), if_neg (Nat.not_lt_of_le roomT)], ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact stateS.stack.trans (stack.trans stateT.stack.symm)
    · exact stateS.key.trans (key.trans stateT.key.symm)
  have expandCall := (public_fragment (ops := wrapperExpandArguments ++ [wrapperExpandCall])
    (selected := []) (by decide +kernel) passed).1
  let expandS := wrapperExpandEntry (wrapperGuard s)
  let expandT := wrapperExpandEntry (wrapperGuard t)
  have layoutS : WrapperExpandCallLayout base s expandS := wrapper_expand_call_layout base s pc room headerS
  have layoutT : WrapperExpandCallLayout base t expandT := wrapper_expand_call_layout base t pcT roomT headerT
  have callRelation : PublicFlow expandCallPublicRegisters expandS expandT := by
    refine ⟨layoutS.pc.trans layoutT.pc.symm, ?_⟩
    intro r member
    simp only [expandCallPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact layoutS.stack.trans (stack.trans layoutT.stack.symm)
    · exact layoutS.key.trans (key.trans layoutT.key.symm)
    · exact layoutS.schedule.trans (stack.trans layoutT.schedule.symm)
  have expansion := expand_public_trace base callRelation layoutS.pc aligned keyS keyT
    a.setup.expand.leaf.body b.setup.expand.leaf.body
    (wrapper_expand_key_bytes base s expandS keyS layoutS a.setup.expand.keyOutsideSaved keyBytesS)
    (wrapper_expand_key_bytes base t expandT keyT layoutT b.setup.expand.keyOutsideSaved keyBytesT)
  have counter := same.regs.regs 11#5 (by simp [wrapperPublicRegisters])
  have input := same.regs.regs 12#5 (by simp [wrapperPublicRegisters])
  have output := same.regs.regs 13#5 (by simp [wrapperPublicRegisters])
  have expandedS := wrapper_expand_effect base s keyS pc aligned room a.setup.expand keyBytesS
  have expandedT := wrapper_expand_effect base t keyT pcT aligned roomT b.setup.expand keyBytesT
  have expanded : PublicFlow [0#5, 2#5, 18#5, 19#5, 20#5, 21#5] (wrapperExpanded s) (wrapperExpanded t) := by
    refine ⟨expandedS.pc.trans expandedT.pc.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact expandedS.stack.trans (stack.trans expandedT.stack.symm)
    · exact expandedS.counter.trans (counter.trans expandedT.counter.symm)
    · exact expandedS.input.trans (input.trans expandedT.input.symm)
    · exact expandedS.target.trans (output.trans expandedT.target.symm)
    · exact expandedS.count.trans (same.count.trans expandedT.count.symm)
  have xorCall := (public_fragment (ops := wrapperHeaderCode ++ wrapperXorArguments ++ [wrapperXorCall])
    (selected := []) (by decide +kernel) expanded).1
  have readyS := wrapper_ready_effect base s keyS pc aligned room a.setup keyBytesS
  have readyT := wrapper_ready_effect base t keyT pcT aligned roomT b.setup keyBytesT
  have ready : PublicFlow ctrXorPublicRegisters (wrapperReady s) (wrapperReady t) := by
    refine ⟨readyS.pc.trans readyT.pc.symm, ?_⟩
    intro r member
    simp only [ctrXorPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact readyS.stack.trans (stack.trans readyT.stack.symm)
    · exact readyS.schedulePtr.trans (stack.trans readyT.schedulePtr.symm)
    · exact readyS.counter.trans (counter.trans readyT.counter.symm)
    · rw [readyS.source, readyT.source, wrapperSource, wrapperSource, same.offset, input]
    · rw [readyS.target, readyT.target, wrapperTarget, wrapperTarget, output]
    · exact readyS.count.trans (same.count.trans readyT.count.symm)
    · exact readyS.mode.trans readyT.mode.symm
  have xorTrace := ctr_xor_public_trace base ready readyS.pc aligned (aes128Expand keyS) (aes128Expand keyT) a.helper b.helper
  obtain ⟨exitS, spS⟩ := wrapper_xor_return_layout base s keyS inputS aligned lengthS inputBytesS a readyS
  obtain ⟨exitT, spT⟩ := wrapper_xor_return_layout base t keyT inputT aligned lengthT inputBytesT b readyT
  have exit : PublicFlow [2#5] (wrapperXorOutput s) (wrapperXorOutput t) := by
    refine ⟨exitS.trans exitT.symm, ?_⟩
    intro r member
    rw [List.mem_singleton.mp member]
    exact spS.trans (stack.trans spT.symm)
  have status := public_fragment (ops := [wrapperSuccessStatus]) (selected := [2#5]) (by decide +kernel) exit
  have saved : PublicFlow [2#5] (wrapperSuccessReady s) (wrapperSuccessReady t) := by
    simpa only [wrapperSuccessReady, runDecoded, List.foldl_cons, List.foldl_nil] using status.2
  have finish := wrapper_return_public saved.pc (saved.regs 2#5 (by simp))
  unfold wrapperSuccessEvents
  have expandedTrace : expandEvents (wrapperExpandEntry (wrapperGuard s)) = expandEvents (wrapperExpandEntry (wrapperGuard t)) := expansion
  rw [guards, expandCall, expandedTrace, xorCall, xorTrace, status.1, finish]

end Crypto.AES128CTR.RISCV64
