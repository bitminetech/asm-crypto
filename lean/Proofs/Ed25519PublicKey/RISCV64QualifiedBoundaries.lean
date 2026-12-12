import Proofs.Ed25519PublicKey.RISCV64QualifiedWrapper

namespace Crypto.Ed25519.PublicKey.RISCV64.Qualified

open Crypto.RISCV64 (CPU Addr Reg memoryEvent)
open Crypto.Poly1305.RISCV64
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (regionSlice_inside)

theorem afterOpen {base : Addr} {root out : CPU} (entry : root.pc = base)
    (pc : out.pc = (enteredExpand root).pc) (regs : out.regs = (enteredExpand root).regs) :
    ExpandABI base root out ∧ out.reg 8#5 = root.reg 11#5 := by
  have args := open_arguments base root entry
  have reg (r : Reg) : out.reg r = (enteredExpand root).reg r := by unfold CPU.reg; rw [regs]
  exact ⟨⟨pc.trans args.1, (reg _).trans args.2.2.1, (reg _).trans args.2.2.2.1,
    (reg _).trans args.2.2.2.2.1, (reg _).trans args.2.1⟩, (reg _).trans args.2.2.2.2.2⟩

theorem afterMultiplySetup {base : Addr} {root current out : CPU}
    (entry : current.pc = base + 38#64) (stack : current.reg 2#5 = root.reg 2#5 - 304#64)
    (pc : out.pc = (execute mulCode current).pc) (regs : out.regs = (execute mulCode current).regs) :
    MultiplyABI base root out := by
  have args := multiplyArguments current
  have reg (r : Reg) : out.reg r = (execute mulCode current).reg r := by unfold CPU.reg; rw [regs]
  have keepSP := FePow.RISCV64.execute_keeps_register mulCode current 2#5 (by decide +kernel)
  refine ⟨pc.trans (args.2.2.2.1.trans ?_), (reg _).trans (keepSP.trans stack),
    (reg _).trans (args.1.trans stack), (reg _).trans (args.2.1.trans ?_),
    (reg _).trans (args.2.2.1.trans (congrArg (· + 64#64) stack)),
    (reg _).trans (args.2.2.2.2.1.trans ?_)⟩
  · rw [entry, BitVec.add_assoc]
    rfl
  · rw [entry, BitVec.add_assoc]
    rfl
  · rw [entry, BitVec.add_assoc]
    rfl

theorem afterEncodeSetup {base : Addr} {root current out : CPU}
    (entry : current.pc = base + 54#64) (stack : current.reg 2#5 = root.reg 2#5 - 304#64)
    (savedOutput : current.reg 8#5 = root.reg 11#5)
    (pc : out.pc = (execute encodeCode current).pc) (regs : out.regs = (execute encodeCode current).regs) :
    EncodeABI base root out := by
  have args := encodeArguments current
  have reg (r : Reg) : out.reg r = (execute encodeCode current).reg r := by unfold CPU.reg; rw [regs]
  have keepSP := FePow.RISCV64.execute_keeps_register encodeCode current 2#5 (by decide +kernel)
  refine ⟨pc.trans (args.2.2.1.trans ?_), (reg _).trans (keepSP.trans stack),
    (reg _).trans (args.1.trans (congrArg (· + 64#64) stack)),
    (reg _).trans (args.2.1.trans savedOutput), (reg _).trans (args.2.2.2.1.trans ?_)⟩
  · rw [entry, BitVec.add_assoc]
    rfl
  · rw [entry, BitVec.add_assoc]
    rfl

open Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Access)
open Crypto.Keccak256 (byteLength)
open FePow.RISCV64 (ByteArea)

private theorem expandControl {s t : CPU} (pc : s.pc = t.pc) (regs : s.regs = t.regs) :
    (execute expandCode s).pc = (execute expandCode t).pc ∧
    (execute expandCode s).regs = (execute expandCode t).regs := by
  simp (config := {decide := true}) [execute, expandCode, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance, pc, regs]

theorem openTrajectory {base root} (layout : Layout base root) (entry : root.pc = base)
    (text : CallerText entryImage base 96 root)
    (env : Environment (scope base root)) (tick : Nat)
    (m : Machine) (board : ScalarBoard m) (state : StateAgrees m root) :
    ∃ next out events, events.length = 18 ∧ Run env tick m root events next out ∧ StateAgrees next out ∧
      SystemRegistersAgree m next ∧
      (∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base root) (memoryEvent a)) ∧
      ExpandABI base root out ∧ out.reg 8#5 = root.reg 11#5 ∧
      ByteArea out (rootFrame root).base 1664 := by
  have even : base.toNat % 2 = 0 := by have := layout.baseAligned; omega
  have atSave : root.pc = base + BitVec.ofNat 64 (byteLength (Part.leading .save)) := by
    rw [entry]
    change base = base + 0#64
    rw [BitVec.add_zero]
  obtain ⟨m1, f1, run1, agr1, sys1, owner1, pc1, regs1, _⟩ :=
    wrapperTrajectory (part := .save) text atSave
      (entry.symm ▸ even) (fun _ => rfl) (by intro h; contradiction) layout.stack env tick m board state
  have openText := run1.text owner1 layout text (fun _ h => .inl h)
  have stagePC : f1.pc = base + 28#64 := by
    rw [pc1]
    change (execute (callerEnter 192) root).pc = _
    rw [(caller_enter_execution root 192).2.1, entry]
  have even1 : f1.pc.toNat % 2 = 0 := by
    rw [stagePC]
    exact forwardEven base 28 even (by decide)
  have nextBoard := board.of_system sys1
  have atExpand : f1.pc = base + BitVec.ofNat 64 (byteLength (Part.leading .expand)) := by
    rw [stagePC]
    rfl
  let head := observePolyCode save root
  let tail := observePolyCode expandCode f1
  obtain ⟨m2, f2, run2, agr2, sys2, owner2, pc2, regs2, _⟩ :=
    wrapperTrajectory (part := .expand) openText atExpand even1 (by intro h; contradiction)
      (by intro h; contradiction) (run1.frameArea layout.stack) env (tick + head.length) m1 nextBoard agr1
  have serial := expandControl pc1 regs1
  have out := afterOpen entry (pc2.trans serial.1) (regs2.trans serial.2)
  refine ⟨m2, f2, head ++ tail, ?_, run1.append run2, agr2, sys1.trans sys2,
    ?_, out.1, out.2, run2.frameArea (run1.frameArea layout.stack)⟩
  · simp only [head, tail, List.length_append, observePolyCode_length]
    decide +kernel
  · intro e seen a present
    exact (List.mem_append.mp seen).elim (fun h => owner1 e h a present) (fun h => owner2 e h a present)

open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.SHA512Blocks (read64_ofLE)

private theorem savedBaseEq (root : CPU) :
    savedBase root = (rootFrame root).base + BitVec.ofNat 64 1552 := by
  unfold savedBase rootFrame Crypto.HMACSHA256.stackRegion
  change root.reg 2#5 - 112#64 = root.reg 2#5 - 1664#64 + 1552#64
  bv_omega

theorem readSaved {base root} (layout : Layout base root) (s t : CPU)
    (same : ∀ p, (regionSlice (rootFrame root) 1552 104).Contains p → t.mem.read8 p = s.mem.read8 p)
    (i : Fin 13) :
    t.mem.read64 (savedBase root + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.read64 (savedBase root + BitVec.ofNat 64 (8 * i.val)) := by
  have valid : (regionSlice (rootFrame root) 1552 104).Valid :=
    regionSlice_valid _ _ _ layout.stack.ram.noWrap (by change _ ≤ 1664; decide)
  have byte (j : Nat) (size : j < 8) :
      t.mem.read8 (savedBase root + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j) =
        s.mem.read8 (savedBase root + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j) := by
    apply same
    have fit : 8 * i.val + j < (regionSlice (rootFrame root) 1552 104).bytes := by
      change 8 * i.val + j < 104
      have := i.isLt
      omega
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, savedBaseEq]
    exact caller_region_contains_offset (regionSlice (rootFrame root) 1552 104) valid _ fit
  rw [← read64_ofLE, ← read64_ofLE]
  congr 2
  apply Vector.ext
  intro j fit
  simp only [Crypto.ChaCha20.readBytes, Vector.getElem_ofFn]
  rw [byte j fit]

end Crypto.Ed25519.PublicKey.RISCV64.Qualified
