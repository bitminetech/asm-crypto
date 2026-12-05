import Proofs.BlsFp12Mul.ARMContext

namespace Crypto.BlsFp12Mul.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine decodeAt fragment_replay checkStraightLine_permitted call_state routineImage)
open Crypto.ChaCha20.ARM64 (execute)

def siteBounds (sites : List (Site × Nat)) : Bool :=
  sites.all (fun (site, o) => decide (o < 368 ∧ o % 4 = 0 ∧ 4*(arguments site).length ≤ o))

theorem checked_bounds : siteBounds stages = true := by decide +kernel

private theorem pc_delta (base : Word) (offset : Nat) (delta : Int) :
    base + BitVec.ofNat 64 offset + BitVec.ofInt 64 (delta - offset) =
      base + BitVec.ofInt 64 delta := by
  rw [BitVec.add_assoc, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
  congr 2
  omega

private theorem link_aligned (base : Word) (offset : Nat) (aligned : base.toNat % 4 = 0)
    (site : offset % 4 = 0) (fits : offset < 368) :
    (base + BitVec.ofNat 64 offset + 4#64).toNat % 4 = 0 := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show offset + 4 < 2^64 by omega),
    Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, aligned]
  omega

private theorem branch_preserves (s : Arm64.State) (d : Word) (r : BitVec 5) (safe : r ≠ 30#5) :
    (execute (.bl d) s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  rw [call_state]
  simp [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, safe]

private theorem branch_link (s : Arm64.State) (d : Word) :
    (execute (.bl d) s).readReg64 .lr = s.pc + 4#64 := by
  rw [call_state]
  simp [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write]

theorem dispatch_frame (site : Site) (offset : Nat) (curr : Arm64.State) :
    (entered site offset curr).readReg64 .x18 = curr.readReg64 .x18 ∧
      (entered site offset curr).vregs = curr.vregs ∧ (entered site offset curr).fpsr = curr.fpsr ∧
      (entered site offset curr).tpidrEl0 = curr.tpidrEl0 := by
  let keep := fun n : Nat => n == 18
  have safe : (arguments site).all (Crypto.AES128CTR.ARM64.preservesRegisters keep) = true := by
    rcases site with ⟨i, op⟩
    cases i <;> cases op <;> rfl
  have h := Crypto.AES128CTR.ARM64.decoded_register_frame keep (arguments site) curr safe
  exact ⟨(branch_preserves _ _ 18#5 (by decide)).trans (h.regs 18#5 (by decide)),
    h.vectors, h.fpsr, h.threadPointer⟩

structure Dispatch (base : Word) (initial before : Arm64.State)
    (site : Site) (offset : Nat) (events : List InstructionObservation) : Prop where
  path : LinkedExecution base before events (entered site offset before)
  trace : ∃ argsEvents, Replay (Image.wrapper.program base) before (arguments site) argsEvents
      (stateArgs site before) ∧
    events = argsEvents ++ [instructionObservation (call site offset) (stateArgs site before)]
  located : Located base initial (entered site offset before) site
  pointers : Pointers initial (entered site offset before)
  link : (entered site offset before).readReg64 .lr = base + BitVec.ofNat 64 (offset + 4)
  memory : (entered site offset before).mem = before.mem

theorem dispatch {base : Word} (c : Invocation base) {s : Arm64.State} {i : Nat} {site : Site}
    {offset : Nat} {tail : List (Site × Nat)}
    (loaded : Loaded base s) (pointers : Pointers c.cpu s) (live : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 i) (baseAligned : base.toNat % 4 = 0)
    (fits : offset < 368 ∧ offset % 4 = 0 ∧ 4*(arguments site).length ≤ offset)
    (certified : checkStages i ((site, offset) :: tail) = true) :
    ∃ events, Dispatch base c.cpu s site offset events := by
  simp only [checkStages, Bool.and_eq_true, beq_iff_eq] at certified
  obtain ⟨⟨⟨start, argsCode⟩, callCode⟩, _⟩ := certified
  let args := stateArgs site s
  let d := BitVec.ofInt 64 (site.operation.callee.armDelta - offset)
  have effect := arguments_effect site s
  have argsPc : args.pc = base + BitVec.ofNat 64 offset := by
    rw [effect.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [start]
    simp only [startOf]
    rw [Nat.sub_add_cancel fits.2.2]
  obtain ⟨prepEvents, check⟩ := fragment_replay argsCode pc (loaded.images .wrapper) (effect.live.trans live)
  have first : LinkedExecution base s prepEvents args :=
    replay_linked (routine := .wrapper) check (checkStraightLine_permitted argsCode)
  have argLive := effect.live.trans live
  have callPath := fetched_call argsPc (by omega : offset < 2^64) argLive
    (first.loaded loaded |>.images .wrapper) (show decodeAt (routineImage arm64Instructions) offset = some (.bl d) from callCode)
  have argsPointers : Pointers c.cpu args :=
    ⟨effect.dst.trans pointers.result, effect.left.trans pointers.left, effect.right.trans pointers.right,
      effect.stack.trans pointers.work⟩
  let child := execute (.bl d) args
  have childPtrs : Pointers c.cpu child := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (branch_preserves args d 19#5 (by decide)).trans argsPointers.result
    · exact (branch_preserves args d 20#5 (by decide)).trans argsPointers.left
    · exact (branch_preserves args d 21#5 (by decide)).trans argsPointers.right
    · rw [show child.sp = args.sp by rfl]
      exact argsPointers.work
  have branchMemory : child.mem = args.mem := rfl
  refine ⟨_, first.append callPath, ⟨prepEvents, check, rfl⟩, ⟨?_, ?_, ?_, ?_, childPtrs.work, ?_, argLive⟩, childPtrs, ?_,
    branchMemory.trans effect.mem⟩
  · change (execute (.bl d) args).pc = _
    rw [call_state]
    change args.pc + d = _
    rw [argsPc]
    exact pc_delta base offset site.operation.callee.armDelta
  · change child.readReg64 .x0 = _
    rw [branch_preserves _ _ 0#5 (by decide), effect.output]
    exact pointers.output site.output
  · change child.readReg64 .x1 = _
    rw [branch_preserves _ _ 1#5 (by decide), effect.first]
    exact pointers.address _
  · intro a present
    change child.readReg64 .x2 = _
    rw [branch_preserves _ _ 2#5 (by decide), effect.second _ present]
    exact pointers.address _
  · change (child.readReg64 .lr).toNat % 4 = 0
    rw [branch_link, argsPc]
    exact link_aligned _ _ baseAligned fits.2.1 fits.1
  · change child.readReg64 .lr = _
    rw [branch_link, argsPc, BitVec.add_assoc, ← BitVec.ofNat_add]

end Crypto.BlsFp12Mul.ARM64
