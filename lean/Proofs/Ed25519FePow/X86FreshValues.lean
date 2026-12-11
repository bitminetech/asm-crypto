import Proofs.Ed25519FePow.X86FreshFragments
import Proofs.Ed25519FePow.X86FreshCopy
import Proofs.Ed25519FeMul.X86Frame

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (bv_add_sub_add_left read8_of_cell write64_cells_outside)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Ed25519.FeMul.X86_64 (argumentPermutation permutation_facts serial_effect program_frame)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_word)
open Crypto.Poly1305.X86_64 (loaded)
open Crypto.X25519.Add (FieldElement)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X25519.Mul.X86_64 (answer nthWord productStack stackBase writes_byteView)
open Crypto.X86_64 (byteView byteView_read byteView_read64 byteView_write64 platformState savedReg)

def fieldAt (s : Cpu) (p : Val) : FieldElement := (memoryWords s p).bytes

theorem field_eq_of_bytes (s t : Cpu) (p : Val)
    (agree : ∀ i : Fin 32, s.mem.read (p + BitVec.ofNat 64 i.val) = t.mem.read (p + BitVec.ofNat 64 i.val)) :
    fieldAt s p = fieldAt t p := by
  have limb (i : Fin 4) :
      s.mem.readSize .q (p + BitVec.ofNat 64 (8 * i.val)) = t.mem.readSize .q (p + BitVec.ofNat 64 (8 * i.val)) := by
    apply Mem.readN_congr _ _ _ 8
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact agree ⟨8 * i.val + j, by have := i.isLt; omega⟩
  have h0 := limb 0
  have h1 := limb 1
  have h2 := limb 2
  have h3 := limb 3
  simp [fieldAt, memoryWords] at h0 h1 h2 h3 ⊢
  rw [h0, h1, h2, h3]

theorem read_outside_write (m : Mem) (p address v : Val) (outside : 8 ≤ (p - address).toNat) :
    (m.writeSize .q address v).read p = m.read p := by
  rw [← byteView_read (m.writeSize .q address v) p, ← byteView_read m p, byteView_write64]
  exact read8_of_cell p (write64_cells_outside (byteView m) address p v outside)

private theorem input_link_separate (square : Bool) (i : Fin 32) (offset : Val)
    (argument : offset = leftOffset square ∨ offset = rightOffset square) :
    8 ≤ (offset + BitVec.ofNat 64 i.val + 8#64).toNat := by
  have bound := i.isLt
  rcases argument with rfl | rfl <;> cases square <;>
    simp only [leftOffset, rightOffset, Bool.false_eq_true, if_false, if_true] <;>
    first
    | change 8 ≤ (BitVec.ofNat 64 64 + BitVec.ofNat 64 i.val + BitVec.ofNat 64 8).toNat
    | change 8 ≤ (BitVec.ofNat 64 32 + BitVec.ofNat 64 i.val + BitVec.ofNat 64 8).toNat
    | change 8 ≤ (BitVec.ofNat 64 0 + BitVec.ofNat 64 i.val + BitVec.ofNat 64 8).toNat
  all_goals rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] <;> omega

private theorem call_keeps_operand {square : Bool} {s : Cpu} (shape : ChildFacts square s)
    (offset : Val) (operand : offset = leftOffset square ∨ offset = rightOffset square) :
    fieldAt (mulEntry square s) (s.regs.get .rsp + offset) = fieldAt s (s.regs.get .rsp + offset) := by
  apply field_eq_of_bytes
  intro i
  rw [shape.memory]
  apply read_outside_write
  rw [BitVec.add_assoc]
  have distance : s.regs.get .rsp + (offset + BitVec.ofNat 64 i.val) - (s.regs.get .rsp - 8#64) =
      offset + BitVec.ofNat 64 i.val + 8#64 := by bv_omega
  rw [distance]
  exact input_link_separate square i offset operand

structure ChildResult (square : Bool) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 (mulCallPC square + 5)
  stack : t.regs.get .rsp = s.regs.get .rsp
  live : t.ms = none
  result : fieldAt t (s.regs.get .rsp + resultOffset square) =
    Crypto.Ed25519.FeMul.reference (fieldAt s (s.regs.get .rsp + leftOffset square))
      (fieldAt s (s.regs.get .rsp + rightOffset square))
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  machine : platformState t = platformState s
  frame : ∀ p : Val, 80 ≤ (p - (s.regs.get .rsp - 80#64)).toNat →
    32 ≤ (p - (s.regs.get .rsp + resultOffset square)).toNat → t.mem.read p = s.mem.read p

theorem ChildSite.result {base : Val} {c : Call base} {square : Bool} {s : Cpu}
    (site : ChildSite c square s)
    (childCode : loaded childInstructions (multiplierArea base).base s) :
    ChildResult square base s (mulOutput square s) := by
  let t := mulEntry square s
  let q := execute argumentPermutation t
  have ready := site.callPlacement
  have facts := site.childFacts
  have args := mulSite_arguments square s site.live
  have grant := site.grants
  have atCall := mulEntry_replays square base c.auth s ready
  have invoke := Crypto.HMACSHA256.X86_64.direct_call (mulSite square s) (mulDisp square) args.live ready.canonical
  have tEq : t = _ := invoke
  have pre : Path base c.auth (mulSite square s) t :=
    ⟨_, .step ready.live (.wrapper atCall.fetched) (.ordinary (.directCall _ rfl)) rfl atCall.grant (.nil _)⟩
  have code := (site.args_path.trans pre).keepsCode c.multiplierCode childCode
  obtain ⟨⟨_, replay⟩, pc, stack⟩ := mulOutput_replays ready code c.multiplierCode grant
  have serial := serial_effect t grant.live grant.left grant.right grant.returnCanonical grant.linkOutside
  have perm := permutation_facts t grant.live
  have res := (mulOutput_exact grant).1
  change fieldAt (mulOutput square s) (t.regs.get .rdx) =
    Crypto.Ed25519.FeMul.reference (fieldAt t (t.regs.get .rdi)) (fieldAt t (t.regs.get .rsi)) at res
  rw [facts.output, facts.left, facts.right, call_keeps_operand facts _ (.inl rfl),
    call_keeps_operand facts _ (.inr rfl)] at res
  obtain ⟨reg, machine⟩ := program_frame replay
  refine ⟨pc, stack.trans args.stack, serial.2.2.2.2, res, ?_, ?_, ?_⟩
  · intro i
    refine (reg i).trans ?_
    change t.regs.get (savedReg i) = _
    rw [tEq]
    have notStack : savedReg i ≠ .rsp := by
      have all : ∀ j : Fin 6, savedReg j ≠ .rsp := by decide +kernel
      exact all i
    simpa [Cpu.push, Cpu.writeMem, Cpu.setRip, Cpu.setReg, Regs.get_set_ne, Ne.symm notStack] using
      (mulSite_frame square s site.live).1 i
  · refine machine.trans ?_
    change platformState t = _
    rw [tEq]
    exact (mulSite_frame square s site.live).2
  · intro p above notOutput
    have address : q.regs.get .rdi = s.regs.get .rsp + resultOffset square :=
      perm.2.2.2.1.trans facts.output
    have lower : stackBase q = s.regs.get .rsp - 80#64 := by
      change q.regs.get .rsp - 72#64 = _
      rw [show q.regs.get .rsp = _ from perm.2.1, facts.stack, BitVec.sub_sub]
      rfl
    have delta : p - (s.regs.get .rsp - 8#64) = p - (s.regs.get .rsp - 80#64) - 72#64 := by bv_omega
    have linkOutside : 8 ≤ (p - (s.regs.get .rsp - 8#64)).toNat := by
      rw [delta, BitVec.toNat_sub_of_le (by exact above |> (show ∀ a : Val, 80 ≤ a.toNat → (72#64 : Val) ≤ a from
        fun a fit => BitVec.le_def.mpr (by change 72 ≤ a.toNat; omega)) _)]
      change 8 ≤ (p - (s.regs.get .rsp - 80#64)).toNat - 72
      omega
    rw [← byteView_read (mulOutput square s).mem p]
    have memEq := serial.1
    change (byteView (execute Crypto.Ed25519.FeMul.X86_64.program t).mem).read8 p = _
    rw [memEq, writes_byteView, productStack, writes_byteView]
    have outsideProd : 64 ≤ (p - stackBase q).toNat := by rw [lower]; omega
    rw [address]
    have keep := (writeWords_outside
      (Crypto.HMACSHA256.ARM64.writeWords (byteView q.mem) (stackBase q)
        (Crypto.X25519.Mul.productWord (Crypto.X25519.Mul.X86_64.inputA q) (Crypto.X25519.Mul.X86_64.inputB q)) 8)
      _ (nthWord (answer q)) 4 p notOutput).trans
      (writeWords_outside (byteView q.mem) _ _ 8 p outsideProd)
    rw [read8_of_cell p keep, byteView_read, show q.mem = _ from perm.1, facts.memory]
    exact read_outside_write _ _ _ _ linkOutside

end Crypto.Ed25519.FePow.X86_64
