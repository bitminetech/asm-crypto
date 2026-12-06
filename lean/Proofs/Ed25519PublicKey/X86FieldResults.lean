import Proofs.Ed25519PublicKey.X86FieldReplay
import Proofs.X25519Add.X86Equal
import Proofs.Curve25519Sub.X86Equal
import Proofs.X25519Mul.X86Frame

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.Ed25519.PublicKey.RISCV64 (FieldOperation)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word writeWords_outside)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.X25519.Add (Words FieldElement RepresentsSum)
open Crypto.X25519.Add.X86_64 (memoryWords storeWords)
open Crypto.X25519.Mul.X86_64 (nthWord)
open Crypto.Reference.Curve25519Sub (RepresentsDifference)
open Crypto.X25519.Mul (RepresentsProduct)

def fieldAt (s : Cpu) (p : Val) : FieldElement := (memoryWords s p).bytes

def fieldReference : FieldOperation → FieldElement → FieldElement → FieldElement → Prop
  | .add => RepresentsSum
  | .sub => RepresentsDifference
  | .mul => RepresentsProduct

private theorem stored_shape (m : Arm64.Memory) (p : Val) (w : Words) :
    storeWords m p w = writeWords m p (nthWord w) 4 := by
  simp [storeWords, writeWords, nthWord]

private theorem field_stored (s : Cpu) (m : Arm64.Memory) (p : Val) (w : Words)
    (stored : byteView s.mem = storeWords m p w) : fieldAt s p = w.bytes := by
  have word (i : Fin 4) :
      s.mem.readSize .q (p + BitVec.ofNat 64 (8 * i.val)) = nthWord w i.val := by
    rw [byteView_read64, stored, stored_shape]
    exact writeWords_word _ _ _ 4 i.val i.isLt (by decide)
  have a : s.mem.readSize .q p = w.low := by simpa [nthWord] using word 0
  have b : s.mem.readSize .q (p + 8#64) = w.midLow := word 1
  have c : s.mem.readSize .q (p + 16#64) = w.midHigh := word 2
  have d : s.mem.readSize .q (p + 24#64) = w.high := word 3
  change (⟨s.mem.readSize .q p, s.mem.readSize .q (p + 8#64),
    s.mem.readSize .q (p + 16#64), s.mem.readSize .q (p + 24#64)⟩ : Words).bytes = w.bytes
  rw [a, b, c, d]

structure FieldResult (op : FieldOperation) (s out : Cpu) : Prop where
  reference : fieldReference op (fieldAt s (s.regs.get .rsi)) (fieldAt s (s.regs.get .rdx))
    (fieldAt out (s.regs.get .rdi))
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  link : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  regs : ∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)
  outside : ∀ p, 32 ≤ (p - s.regs.get .rdi).toNat →
    (op = .mul → 64 ≤ (p - Crypto.X25519.Mul.X86_64.stackBase s).toNat) →
    (byteView out.mem).cells p = (byteView s.mem).cells p
  live : out.ms = none

structure FieldReturn (s : Cpu) : Prop where
  target : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  outside : ∀ j : Fin 8, 32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j.val - s.regs.get .rdi).toNat

private theorem leaf_return (op : FieldOperation) (s body : Cpu) (w : Words)
    (memory : byteView body.mem = storeWords (byteView s.mem) (s.regs.get .rdi) w)
    (refines : fieldReference op (fieldAt s (s.regs.get .rsi)) (fieldAt s (s.regs.get .rdx)) w.bytes)
    (ready : FieldReturn s) (live : body.ms = none) (rsp : body.regs.get .rsp = s.regs.get .rsp)
    (regs : ∀ i : Fin 6, body.regs.get (savedReg i) = s.regs.get (savedReg i)) :
    FieldResult op s (step returnInstr body) := by
  have link : body.mem.readSize .q (body.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [rsp, byteView_read64, byteView_read64, memory, stored_shape]
    exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (ready.outside j))
  have effect := return_effect body (by simp [Cpu.stopped, live]) (link.symm ▸ ready.target)
  rw [effect]
  refine ⟨?_, ?_, link, ?_, ?_, live⟩
  · change fieldReference op (fieldAt s (s.regs.get .rsi)) (fieldAt s (s.regs.get .rdx))
      (fieldAt body (s.regs.get .rdi))
    rw [field_stored _ _ _ w memory]
    exact refines
  · rw [Regs.get_set_same, rsp]
  · intro i
    have notStack : ∀ i : Fin 6, GPR.rsp ≠ savedReg i := by decide +kernel
    rw [Regs.get_set_ne _ _ _ _ (notStack i)]
    exact regs i
  · intro p apart _
    change (byteView body.mem).cells p = _
    rw [memory, stored_shape]
    exact writeWords_outside _ _ _ _ p apart

private theorem add_keeps (s : Cpu) (code : List Instr) (live : s.ms = none)
    (program : ∀ i ∈ code, i ∈ Crypto.X25519.Add.X86_64.body)
    (r : GPR) (safe : r ∉ Crypto.X25519.Add.X86_64.clobbers) :
    (execute code s).regs.get r = s.regs.get r := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    have ctx := Crypto.X25519.Add.X86_64.body_context i (program _ (by simp)) s live
    exact (ih (step i s) ctx.1 (fun j h => program j (List.mem_cons_of_mem _ h))).trans (ctx.2 r safe)

private theorem sub_keeps (s : Cpu) (code : List Instr) (live : s.ms = none)
    (program : ∀ i ∈ code, i ∈ Crypto.Curve25519Sub.X86_64.body)
    (r : GPR) (safe : r ∉ Crypto.Curve25519Sub.X86_64.clobbers) :
    (execute code s).regs.get r = s.regs.get r := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih =>
    have ctx := Crypto.Curve25519Sub.X86_64.body_context i (program _ (by simp)) s live
    exact (ih (step i s) ctx.1 (fun j h => program j (List.mem_cons_of_mem _ h))).trans (ctx.2 r safe)

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem fieldAdd_result (s : Cpu) (live : s.ms = none) (ret : FieldReturn s) :
    FieldResult .add s (execute (fieldOperations .add) s) := by
  let body := Crypto.X25519.Add.X86_64.body
  obtain ⟨mem, active, refines⟩ := Crypto.X25519.Add.X86_64.body_serial s live
  have preserved (r : GPR) (h : r ∉ Crypto.X25519.Add.X86_64.clobbers) :=
    add_keeps s body live (fun _ h => h) r h
  rw [show execute (fieldOperations .add) s = _ from Crypto.X25519.Add.X86_64.program_end s]
  have saved : ∀ i : Fin 6, savedReg i ∉ Crypto.X25519.Add.X86_64.clobbers := by decide +kernel
  exact leaf_return .add s _ _ mem refines ret active (preserved _ (by decide)) (fun i => preserved _ (saved i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem fieldSub_result (s : Cpu) (live : s.ms = none) (ret : FieldReturn s) :
    FieldResult .sub s (execute (fieldOperations .sub) s) := by
  let body := Crypto.Curve25519Sub.X86_64.body
  obtain ⟨mem, active, refines⟩ := Crypto.Curve25519Sub.X86_64.body_serial s live
  have preserved (r : GPR) (h : r ∉ Crypto.Curve25519Sub.X86_64.clobbers) :=
    sub_keeps s body live (fun _ h => h) r h
  rw [show execute (fieldOperations .sub) s = _ from Crypto.Curve25519Sub.X86_64.program_end s]
  have saved : ∀ i : Fin 6, savedReg i ∉ Crypto.Curve25519Sub.X86_64.clobbers := by decide +kernel
  exact leaf_return .sub s _ _ mem refines ret active (preserved _ (by decide)) (fun i => preserved _ (saved i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem fieldMul_result {base authority s} (place : FieldPlacement .mul base authority s) :
    FieldResult .mul s (execute (fieldOperations .mul) s) := by
  let out := execute (fieldOperations .mul) s
  have access := place.mul rfl
  have serial := Crypto.X25519.Mul.X86_64.serial_effect s place.live access.left access.right access.link access.separate
  obtain ⟨events, path⟩ := field_replays .mul base authority s place
  have code : fieldImage .mul = Crypto.X25519.Mul.X86_64.instructions := fieldImages_checked.2.2.1
  change Crypto.Poly1305.X86_64.Replay (fieldImage .mul) base authority s
    Crypto.X25519.Mul.X86_64.program events out at path
  rw [code] at path
  have abi := Crypto.X25519.Mul.X86_64.program_frame path
  have writes := Crypto.X25519.Mul.X86_64.writes_byteView
    (Crypto.X25519.Mul.X86_64.productStack s) (s.regs.get .rdi)
    (Crypto.X25519.Mul.X86_64.nthWord (Crypto.X25519.Mul.X86_64.answer s)) 4
  have memory : byteView out.mem = storeWords (byteView (Crypto.X25519.Mul.X86_64.productStack s))
      (s.regs.get .rdi) (Crypto.X25519.Mul.X86_64.answer s) := by
    rw [show out.mem = _ from serial.memory, writes, stored_shape]
  refine ⟨?_, serial.stack, serial.returns, abi.1, ?_, serial.live⟩
  · rw [field_stored _ _ _ _ memory]
    exact Crypto.X25519.Mul.X86_64.answer_reference s
  · intro p outside scratch
    rw [show (byteView out.mem).cells p = _ from congrArg (fun m => m.cells p) memory,
      stored_shape, writeWords_outside _ _ _ _ _ outside]
    unfold Crypto.X25519.Mul.X86_64.productStack
    rw [Crypto.X25519.Mul.X86_64.writes_byteView]
    exact writeWords_outside _ _ _ _ _ (scratch rfl)

end Crypto.Ed25519.PublicKey.X86_64
