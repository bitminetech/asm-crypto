import Proofs.BlsFp2Sqrt.ARMArguments

namespace Crypto.BlsFp2Sqrt.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Poly1305.ARM64 (local_keeps_read)

theorem keeps_read {ι : Type} {images : ι → Program} {s out : State} {events : List InstructionObservation}
    (path : LinkedExecution images s events out) (p : Address) (n : Nat)
    (can : s.mem.canRead p n = true) : out.mem.canRead p n = true := by
  induction path with
  | nil => exact can
  | @step before after instruction routine actions allow live fetched fromMem rest ih =>
    apply ih
    cases allow with
    | localStep admissible => exact local_keeps_read instruction admissible _ _ _ can
    | call => exact can
    | pure effects => rwa [effects.keepsMemory]

theorem keeps_write {ι : Type} {images : ι → Program} {s out : State} {events : List InstructionObservation}
    (path : LinkedExecution images s events out) (p : Address) (n : Nat)
    (can : s.mem.canWrite p n = true) : out.mem.canWrite p n = true := by
  simp only [Arm64.Memory.canWrite, Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm path.keeps_permissions] at *
  exact can

structure Pointers (base : Address) (origin now : State) : Prop where
  input : now.readReg64 .x20 = (inputArea origin).base
  output : now.readReg64 .x19 = (outputArea origin).base
  exponent : now.readReg64 .x23 = (exponentArea base).base
  work : now.sp = (workArea origin).base

theorem Captured.pointers {base : Address} {s : State} (c : Captured base s) :
    Pointers base s (captured s) := ⟨c.input, c.output, c.exponent, c.sp⟩

theorem Pointers.address {base : Address} {s t : State} (h : Pointers base s t) (op : Pointer) :
    Crypto.BlsFp2Sqrt.ARM64.address t op = op.address base s := by
  cases op with
  | input lane => rw [Crypto.BlsFp2Sqrt.ARM64.address, h.input]; rfl
  | work lane =>
    rw [Crypto.BlsFp2Sqrt.ARM64.address, h.work]
    change (s.sp - 1328#64 + 1040#64) + BitVec.ofNat 64 (48 * lane.val) =
      s.sp - 1328#64 + BitVec.ofNat 64 (1040 + 48 * lane.val)
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  | sqrtExponent => exact h.exponent

structure Context (base : Address) (origin now : State) : Prop where
  loaded : ∀ i, (imageAt base i).CodeLoaded now.mem
  read : ∀ p, origin.mem.canRead p 1 = true → now.mem.canRead p 1 = true
  write : ∀ p, origin.mem.canWrite p 1 = true → now.mem.canWrite p 1 = true
  constants : ∀ p, constantsMember base p → now.mem.cells p = origin.mem.cells p
  input : ∀ p, (inputArea origin).Contains p → now.mem.cells p = origin.mem.cells p
  saved : ∀ p, (savedArea origin).Contains p → now.mem.cells p = (captured origin).mem.cells p
  outside : ∀ p, ¬(frame origin).Contains p → now.mem.cells p = origin.mem.cells p

theorem Context.advance {base : Address} {origin s t : State} {events}
    (ctx : Context base origin s) (path : LinkedExecution (imageAt base) s events t)
    (keepConstants : ∀ p, constantsMember base p → t.mem.cells p = s.mem.cells p)
    (keepInput : ∀ p, (inputArea origin).Contains p → t.mem.cells p = s.mem.cells p)
    (keepSaved : ∀ p, (savedArea origin).Contains p → t.mem.cells p = s.mem.cells p)
    (keepOutside : ∀ p, ¬(frame origin).Contains p → t.mem.cells p = s.mem.cells p) :
    Context base origin t :=
  ⟨fun i => path.keeps_code (ctx.loaded i),
    fun p allowed => keeps_read path p 1 (ctx.read p allowed),
    fun p allowed => keeps_write path p 1 (ctx.write p allowed),
    fun p member => (keepConstants p member).trans (ctx.constants p member),
    fun p member => (keepInput p member).trans (ctx.input p member),
    fun p member => (keepSaved p member).trans (ctx.saved p member),
    fun p member => (keepOutside p member).trans (ctx.outside p member)⟩

def nestedFrame (s : State) (bytes : Nat) : Region := ⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩

theorem nested_frame_eq {base : Address} {s t : State}
    (held : Pointers base s t) (bytes : Nat) (fits : bytes ≤ 1040) :
    nestedFrame t bytes = regionSlice (frame s) (1040 - bytes) bytes := by
  unfold nestedFrame regionSlice
  rw [held.work, work_base]
  have offset : BitVec.ofNat 64 (1040 - bytes) + BitVec.ofNat 64 bytes = 1040#64 := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel fits]
  simp only [Region.mk.injEq, and_true]
  change (s.sp - 288#64) - BitVec.ofNat 64 bytes =
    s.sp - 1328#64 + BitVec.ofNat 64 (1040 - bytes)
  bv_omega

theorem nested_frame_valid {base : Address} (c : Invocation base) {s : State}
    (held : Pointers base c.cpu s) (bytes : Nat) (fits : bytes ≤ 1040) :
    (nestedFrame s bytes).Valid := by
  rw [nested_frame_eq held bytes fits]
  exact regionSlice_valid _ _ _ (frame_valid c) (by change 1040 - bytes + bytes ≤ 1328; omega)

theorem nested_frame_inside {base : Address} (c : Invocation base) {s : State}
    (held : Pointers base c.cpu s) (bytes : Nat) (fits : bytes ≤ 1040) (p : Address)
    (member : (nestedFrame s bytes).Contains p) :
    (childArea c.cpu).Contains p := by
  rw [nested_frame_eq held bytes fits] at member
  have whole := regionSlice_valid (frame c.cpu) 0 1040 (frame_valid c)
    (by change 0 + 1040 ≤ 1328; decide)
  apply regionSlice_inside _ (1040 - bytes) bytes whole (by
      change 1040 - bytes + bytes ≤ 1040; omega) p
  simpa [childArea, regionSlice, BitVec.add_zero] using member

end Crypto.BlsFp2Sqrt.ARM64
