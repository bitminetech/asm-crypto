import Proofs.Ed25519Verify.RISCV64FlagRun

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg Width)
open Crypto.RISCV64.SailPort hiding scalar
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText observePolyCode)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment)
open Crypto.Poly1305.RISCV64 (Op dataEvents execute scalar)
open Crypto.BlsFpSqrt.ARM64.Restricted (view)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_register)
open Crypto.Ed25519.Hash.RISCV64 (PlatformRegister)
open Crypto.ARM64.Imported (read8_of_cell)
open private compareLane load from Proofs.Ed25519Verify.RISCV64FinalBlocks

def comparePair (s : CPU) (off : Nat) : List Access :=
  [.read (s.reg 2#5 + BitVec.ofNat 64 off) .double, .read (s.reg 18#5 + BitVec.ofNat 64 off) .double]

def compareLoads (s : CPU) : List Access :=
  comparePair s 0 ++ comparePair s 8 ++ comparePair s 16 ++ comparePair s 24

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem compareData (s : CPU) : dataEvents comparePrefix s = compareLoads s := by
  simp (config := {decide := true}) [compareLoads, comparePair, comparePrefix, compareLane, load, scalar, dataEvents,
    Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg]

private theorem compareAdvance (s : CPU) : (execute comparePrefix s).pc = s.pc + 58#64 := by
  simp (config := {decide := true}) [comparePrefix, compareLane, load, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.advance, CPU.put, BitVec.add_assoc]

private theorem setEqRegs (s t : CPU) (same : s.regs = t.regs) :
    (setEqual.step s).regs = (setEqual.step t).regs := by
  simp only [setEqual, Crypto.Ed25519.PublicKey.RISCV64.NativeOp.step, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, CPU.put, CPU.advance, CPU.reg, same]
  rfl

private theorem setEqKeep (s : CPU) (r : Reg) (h : r ≠ 6#5) : (setEqual.step s).reg r = s.reg r := by
  change ((s.advance 4).put 6#5 (if s.reg 6#5 = 0#64 then 1#64 else 0#64)).reg r = _
  rw [Crypto.RISCV64.reg_put, if_neg h]
  simp only [CPU.advance]
  by_cases zero : r = (0 : Reg)
  · subst r; exact (Crypto.RISCV64.reg_zero s).symm
  · split
    · contradiction
    · rfl

attribute [local irreducible] comparePrefix fieldAt in
set_option maxRecDepth 16000 in
theorem compare_run {scope : BorrowScope} {base : Addr} {root s : CPU}
    (text : CallerText image base extent s)
    (held : ∀ i < extent, scope.protected (base + BitVec.ofNat 64 i))
    (fixed : ∀ i < extent, ¬scope.exclusive (base + BitVec.ofNat 64 i))
    (pc : s.pc = base + 346#64) (even : base.toNat % 2 = 0) (loc : Locals root s)
    (encoded : ReadArea scope s (slot s 0 32)) (supplied : ReadArea scope s ⟨s.reg 18#5, 32⟩)
    (alignA : (s.reg 2#5).toNat % 8 = 0) (alignB : (s.reg 18#5).toNat % 8 = 0)
    (env : Environment scope) (tick : Nat) (m : Machine) (board : ScalarBoard m) (state : StateAgrees m s) :
    ∃ next out, Progress scope env tick m s (observePolyCode comparePrefix s ++ [[.fetch (base + 404#64) 4]]) next out ∧
      out.pc = base + 408#64 ∧ Locals root out ∧ KeepsPlatform s out ∧
      out.reg 6#5 = (if fieldAt s (s.reg 2#5) = fieldAt s (s.reg 18#5) then 1#64 else 0#64) := by
  have grants : ∀ a ∈ dataEvents LocalBlock.compare.code (view scope s),
      a.permitted (view scope s).mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    change ∀ a ∈ dataEvents comparePrefix (view scope s), _
    rw [compareData]
    intro a hit
    have grant (off : Nat) (fit : off + 8 ≤ 32)
        (aligned : (BitVec.ofNat 64 off).toNat % 8 = 0) (h : a ∈ comparePair (view scope s) off) :
        a.permitted (view scope s).mem = true ∧ RAMWindow a.span.1 a.span.2 := by
      simp only [comparePair, List.mem_cons, List.mem_nil_iff, or_false, view_register] at h
      rcases h with rfl | rfl
      · have ga := read_word encoded off fit
          (by simp only [slot, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
              exact Crypto.Poly1305.RISCV64.aligned_add _ _ alignA aligned)
        simpa only [slot, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using ga
      · exact read_word supplied off fit (Crypto.Poly1305.RISCV64.aligned_add _ _ alignB aligned)
    simp only [compareLoads, List.mem_append] at hit
    rcases hit with ((h | h) | h) | h
    · exact grant 0 (by decide) (by decide) h
    · exact grant 8 (by decide) (by decide) h
    · exact grant 16 (by decide) (by decide) h
    · exact grant 24 (by decide) (by decide) h
  obtain ⟨mid, u, front, comparison⟩ := local_run .compare text held pc even grants env tick m board state
  have prePC := comparison.pc.trans (compareAdvance s)
  have midPC : u.pc = base + 404#64 := by rw [prePC, pc, BitVec.add_assoc]; rfl
  have midText := text_after front text held fixed
  have here (i : Nat) (hi : i < 4) : scope.protected (u.pc + BitVec.ofNat 64 i) := by
    rw [midPC, BitVec.add_assoc, ← BitVec.ofNat_add]
    apply held
    have : extent = 492 := by decide +kernel
    omega
  have atSet := seqz_run midText midPC here (by rw [midPC]; exact even_add even 404 (by decide))
    env (tick + (observePolyCode comparePrefix s).length) mid (board.of_system front.system) front.state
  obtain ⟨next, out, back, opc, regs, _⟩ := atSet
  have run := front.append back
  rw [midPC] at run
  have reg (r : Reg) : out.reg r = (setEqual.step u).reg r := by simp only [CPU.reg, regs]
  have stable (r : Reg) (h : r ≠ 6#5) : out.reg r = u.reg r := (reg r).trans (setEqKeep u r h)
  have uLoc := comparison.locals loc
  refine ⟨next, out, run, ?_, ⟨(stable 2 (by decide)).trans uLoc.1,
    (stable 8 (by decide)).trans uLoc.2.1, (stable 9 (by decide)).trans uLoc.2.2.1,
    (stable 18 (by decide)).trans uLoc.2.2.2.1, (stable 19 (by decide)).trans uLoc.2.2.2.2⟩, ?_, ?_⟩
  · rw [opc]
    change u.pc + 4#64 = _
    rw [midPC, BitVec.add_assoc]
    rfl
  · intro r h
    have fix : r ≠ 6#5 := by rcases h with rfl | rfl <;> decide
    exact (stable r fix).trans (comparison.platform r h)
  · rw [reg]
    have same := setEqRegs u (execute comparePrefix s) comparison.registers
    have exactRegister : (setEqual.step u).reg 6#5 = (compared s).reg 6#5 := by
      unfold CPU.reg
      rw [show (compared s).regs = (setEqual.step (execute comparePrefix s)).regs from rfl, same]
    exact exactRegister.trans (compared_effect s).1

end Crypto.Ed25519.Verify.RISCV64
