import Proofs.X25519Invert.ARM64TableLoaded

namespace Crypto.X25519.Invert.ARM64

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

open Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.AES128CTR.ARM64 (RegisterFrame nativeSaved decoded_register_frame)
open Crypto.X25519.Add.ARM64 (storeWords)
open Crypto.ARM64.Imported (canRead_write64)


theorem StackGrants.transport {s out : Arm64.State} (grants : StackGrants s)
    (sp : out.sp = s.sp) (mem : out.mem = s.mem)
    (input : out.readReg64 .x21 = s.readReg64 .x21) : StackGrants out := by
  constructor
  · unfold Arm64.State.spAligned
    rw [sp]
    exact grants.aligned
  · rw [input, mem]; exact grants.input
  · rw [sp, mem]; exact grants.sourceWrite
  · rw [sp, mem]; exact grants.source
  · rw [sp, mem]; exact grants.accumulator
  · rw [sp, mem]; exact grants.output
  · rw [sp, mem]; exact grants.scratchRead
  · rw [sp, mem]; exact grants.scratchWrite

private theorem table_grants (s : Arm64.State) {i : Nat} (fits : i < 255)
    (counter : s.readReg64 .x20 = BitVec.ofNat 64 i)
    (read : s.mem.canRead (tableAddress s i) 8 = true)
    (word : s.mem.read64 (tableAddress s i) = exponentWord (i / 64))
    (grants : StackGrants s) : StackGrants (runDecoded exponentTest s) := by
  let ready := runDecoded beforeExponentBranch s
  have frame : RegisterFrame nativeSaved s ready := decoded_register_frame _ _ _ (by decide +kernel)
  have readyFacts := table_prefix_effect s fits counter read word
  have prepared := grants.transport readyFacts.2.2.2.2.1 readyFacts.2.2.2.1 (frame.regs 21#5 (by decide))
  let shifted := execute variableShift ready
  have shiftedOK : StackGrants shifted :=
    prepared.transport (by dsimp only [shifted]; rw [shift_effect]; rfl) (variableShift_memory ready) (by
      rw [show shifted = execute variableShift ready from rfl, shift_effect, reg_advance]
      rfl)
  change StackGrants (execute skipProduct shifted)
  apply shiftedOK.transport _ (skipProduct_memory shifted) _
  · rw [skip_effect]
    split <;> rfl
  · rw [skip_effect]
    split <;> rfl

theorem round_resources {base : BitVec 64} (s : Arm64.State) (i : Fin 255)
    (pc : s.pc = base + 0x38#64) (index : s.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (loaded : (image base).CodeLoaded s.mem)
    (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (exponentLoaded : (exponentImage base).CodeLoaded s.mem)
    (live : s.status = .Running) (grants : StackGrants s) : RoundResources s i := by
  have square := CallSite.square.callee_resources s grants
  obtain ⟨⟨_, path⟩, effect, _, squarePC, _, _, counter⟩ :=
    CallSite.square.runMultiply pc loaded mulLoaded live square
  have mapped := path.keeps_code exponentLoaded
  obtain ⟨read, word⟩ := loaded_table_limb mapped (i.val / 64) (by have := i.isLt; omega)
  have address : tableAddress (productCall .square s) i.val =
      base + BitVec.ofNat 64 exponentOffset + BitVec.ofNat 64 (8 * (i.val / 64)) := by
    unfold tableAddress productCall
    rw [squarePC]
    change ((base + 68#64) + 4#64) + 1136#64 + BitVec.ofNat 64 (8 * (i.val / 64)) =
      base + 1208#64 + BitVec.ofNat 64 (8 * (i.val / 64))
    rw [BitVec.add_assoc base 68#64 4#64, show 68#64 + 4#64 = 72#64 by rfl,
      BitVec.add_assoc base 72#64 1136#64]
    rfl
  rw [← address] at read word
  have after := table_grants _ i.isLt (counter.trans index) read word
    (CallSite.square.keeps_grants s _ rfl effect grants)
  refine ⟨square, read, word, fun _ => ?_, fun _ => CallSite.multiply.callee_resources _ after⟩
  refine ⟨after.aligned, by simpa using after.source 0, after.source 1, after.source 2, after.source 3, ?_, ?_, ?_, ?_⟩
  · simpa using after.output 0
  · have h := after.output 1
    change (afterSquare s).mem.canWrite ((afterSquare s).sp + 32#64 + 8#64) 8 = true at h
    rw [BitVec.add_assoc] at h
    exact h
  · have h := after.output 2
    change (afterSquare s).mem.canWrite ((afterSquare s).sp + 32#64 + 16#64) 8 = true at h
    rw [BitVec.add_assoc] at h
    exact h
  · have h := after.output 3
    change (afterSquare s).mem.canWrite ((afterSquare s).sp + 32#64 + 24#64) 8 = true at h
    rw [BitVec.add_assoc] at h
    exact h

private theorem StackGrants.setPC {s : Arm64.State} (g : StackGrants s) (pc : BitVec 64) :
    StackGrants (s.setPC pc) := by
  exact g.transport rfl rfl (reg_set_pc s pc .x21)

private theorem latch_grants (s : Arm64.State) (grants : StackGrants s) :
    StackGrants (runDecoded advanceRound s) := by
  let decremented := execute (.addSubImm .W64 .SUBS .x20 .x20 1 false) s
  have unchanged : decremented.sp = s.sp ∧ decremented.mem = s.mem ∧
      decremented.readReg64 .x21 = s.readReg64 .x21 := by
    simp (config := {decide := true}) [decremented, execute, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.setPState, Arm64.State.advancePC, Arm64.State.readReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x20, Arm64.Reg.x21]
  change StackGrants (execute (.bCond .GE (-76#64)) decremented)
  change StackGrants (if Arm64.ConditionHolds .GE decremented.pstate then
    decremented.setPC (decremented.pc + (-76#64)) else decremented.advancePC)
  have ready := grants.transport unchanged.1 unchanged.2.1 unchanged.2.2
  split
  · exact ready.setPC _
  · change StackGrants (decremented.setPC (decremented.pc + 4))
    exact ready.setPC _

theorem round_keeps_grants {base : BitVec 64} (s : Arm64.State) (i : Fin 255)
    (pc : s.pc = base + 0x38#64) (index : s.readReg64 .x20 = BitVec.ofNat 64 i.val)
    (loaded : (image base).CodeLoaded s.mem)
    (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (grants : StackGrants s) (resources : RoundResources s i) :
    StackGrants (runRound s i) := by
  obtain ⟨⟨_, square⟩, serial, _, squarePC, _, _, counter⟩ :=
    CallSite.square.runMultiply pc loaded mulLoaded live resources.square
  have tablePC : (productCall .square s).pc = base + 0x48#64 := by
    rw [show (productCall .square s).pc = _ from squarePC, BitVec.add_assoc]
    rfl
  have branchGrants : StackGrants (afterSquare s) := table_grants _ i.isLt (counter.trans index)
    resources.tableRead resources.tableWord (CallSite.square.keeps_grants s _ rfl serial grants)
  apply latch_grants
  unfold afterProducts
  split
  · rename_i selected
    obtain ⟨⟨_, test⟩, branch⟩ := table_replay _ i.isLt tablePC (counter.trans index)
      (square.keeps_code loaded) square.final_running resources.tableRead resources.tableWord
    have atCall : (afterSquare s).pc = base + 0x5c#64 := by simpa only [selected, if_true] using branch
    have path := square.append test
    obtain ⟨_, effect, _⟩ := CallSite.multiply.runMultiply atCall
      (path.keeps_code loaded) (path.keeps_code mulLoaded) path.final_running (resources.multiply selected)
    have keep := CallSite.multiply.keeps_grants _ _ rfl effect branchGrants
    let m := productCall .multiply (afterSquare s)
    change StackGrants (m.setPC (m.pc + 20#64))
    exact keep.setPC _
  · rename_i selected
    let a := afterSquare s
    have facts := retain_effect a (resources.retain (by simpa only [Bool.not_eq_true] using selected))
    have frame : RegisterFrame nativeSaved a (runDecoded retainSquare a) :=
      decoded_register_frame _ _ _ (by decide +kernel)
    have readable (p : BitVec 64) (n : Nat) (before : a.mem.canRead p n = true) :
        (runDecoded retainSquare a).mem.canRead p n = true := by
      rw [facts.1]
      unfold storeWords
      iterate 4 apply canRead_write64
      exact before
    have writable (p : BitVec 64) (n : Nat) :
        (runDecoded retainSquare a).mem.canWrite p n = a.mem.canWrite p n := by
      rw [facts.1]
      simp [storeWords]
    have sp := facts.2.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold Arm64.State.spAligned
      rw [sp]
      exact branchGrants.aligned
    · intro i
      rw [frame.regs 21#5 (by decide)]
      exact readable _ _ (branchGrants.input i)
    · intro i
      rw [sp, writable]
      exact branchGrants.sourceWrite i
    · intro i
      rw [sp]
      exact readable _ _ (branchGrants.source i)
    · intro i
      rw [sp]
      exact readable _ _ (branchGrants.accumulator i)
    · intro i
      rw [sp, writable]
      exact branchGrants.output i
    · intro i
      rw [sp]
      exact readable _ _ (branchGrants.scratchRead i)
    · intro i
      rw [sp, writable]
      exact branchGrants.scratchWrite i

theorem loop_resources {base : BitVec 64} (s : Arm64.State) (n : Nat) (fits : n < 255)
    (pc : s.pc = base + 0x38#64) (index : s.readReg64 .x20 = BitVec.ofNat 64 n)
    (loaded : (image base).CodeLoaded s.mem)
    (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (exponentLoaded : (exponentImage base).CodeLoaded s.mem)
    (live : s.status = .Running) (grants : StackGrants s) : LoopResources n fits s := by
  induction n generalizing s with
  | zero =>
    exact round_resources s ⟨0, fits⟩ pc index loaded mulLoaded exponentLoaded live grants
  | succ n ih =>
    have current := round_resources s ⟨n + 1, fits⟩ pc index loaded mulLoaded exponentLoaded live grants
    have keep := round_keeps_grants s ⟨n + 1, fits⟩ pc index loaded mulLoaded live grants current
    obtain ⟨⟨_, path⟩, nextPC, nextCounter⟩ :=
      round_replay s ⟨n + 1, fits⟩ pc index loaded mulLoaded live current
    have next : (runRound s ⟨n + 1, fits⟩).readReg64 .x20 = BitVec.ofNat 64 n := by
      rw [nextCounter, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    exact ⟨current, ih _ (by omega) (by simpa using nextPC) next (path.keeps_code loaded)
      (path.keeps_code mulLoaded) (path.keeps_code exponentLoaded) path.final_running keep⟩

theorem loop_keeps_grants {base : BitVec 64} (s : Arm64.State) (n : Nat) (fits : n < 255)
    (pc : s.pc = base + 0x38#64) (index : s.readReg64 .x20 = BitVec.ofNat 64 n)
    (loaded : (image base).CodeLoaded s.mem)
    (mulLoaded : (Routine.multiply.image base).CodeLoaded s.mem)
    (live : s.status = .Running) (grants : StackGrants s)
    (resources : LoopResources n fits s) : StackGrants (runLoop n fits s) := by
  induction n generalizing s with
  | zero =>
    exact round_keeps_grants s ⟨0, fits⟩ pc index loaded mulLoaded live grants resources
  | succ n ih =>
    obtain ⟨current, further⟩ := resources
    have keep := round_keeps_grants s ⟨n + 1, fits⟩ pc index loaded mulLoaded live grants current
    obtain ⟨⟨_, path⟩, nextPC, nextCounter⟩ :=
      round_replay s ⟨n + 1, fits⟩ pc index loaded mulLoaded live current
    have next : (runRound s ⟨n + 1, fits⟩).readReg64 .x20 = BitVec.ofNat 64 n := by
      rw [nextCounter, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    exact ih _ (by omega) (by simpa using nextPC) next (path.keeps_code loaded)
      (path.keeps_code mulLoaded) path.final_running keep further

end Crypto.X25519.Invert.ARM64
