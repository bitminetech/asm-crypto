import Proofs.KzgCosetFft.RISCVConstants
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000
namespace Crypto.Kzg.CosetFft.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint stackRegion stackRegion_slice)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.BatchInverse (Stack)
open Crypto.Kzg.Fft (Request Layout)
open Crypto.Baseline (BorrowScope)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Memory)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell allPerm_true_iff)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restrictPerm restricted_read8 restricted_exec)
open Crypto.Kzg.Fft.RISCV64 (Piece)
open Crypto.Kzg.Fft.RISCV64.Linked (Loaded)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrSub (modulusWords)

abbrev pieces (base : Addr) := Fft.RISCV64.images (fftBase base)

structure FftImage (base : Addr) (s : CPU) : Prop where
  code : Loaded (pieces base) s.mem
  place : ∀ r : Piece, ChunkCodePlacement ((pieces base).bytes r) ((pieces base).address r) s.mem
  aligned : ∀ r, ((pieces base).address r).toNat % 2 = 0
  poolAlign : (poolText base).base.toNat % 8 = 0
  modulusMatches : readLimbs s.mem (poolText base).base = modulusWords
  inverseMatches : s.mem.read64 ((poolText base).base + 32#64) = BitVec.ofNat 64 negInverse
  mulSuffix : ∀ i : Fin 2, s.mem.read8 ((pieces base).address .mul +
    BitVec.ofNat 64 (byteLength FrMul.riscvInstructions + i.val)) = FrMul.riscvFetchSuffix[i.val]!.toBitVec
  addSuffix : ∀ i : Fin 2, s.mem.read8 ((pieces base).address .add +
    BitVec.ofNat 64 (byteLength FrAdd.riscvInstructions + i.val)) = FrAdd.riscvFetchSuffix[i.val]!.toBitVec
  subSuffix : ∀ i : Fin 2, s.mem.read8 ((pieces base).address .sub +
    BitVec.ofNat 64 (byteLength FrSub.riscvInstructions + i.val)) = FrSub.riscvFetchSuffix[i.val]!.toBitVec

open scoped Classical
private theorem scoped_write (scope : BorrowScope) (m : Memory) (p : Addr) :
    (((restrictMem scope m).perm p).w && !((restrictMem scope m).perm p).x) =
      (((m.perm p).w && !(m.perm p).x) && decide (scope.exclusive p)) := by
  by_cases holds : scope.protected p
  · cases h : m.cells p with
    | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, Arm64.Perm.rwx]
    | some c =>
      rcases c with ⟨perm, value⟩
      cases perm <;>
        simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, Arm64.Perm.rwx,
          Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  · have outside : ¬scope.exclusive p := fun hit => holds (.inr hit)
    cases h : m.cells p with
    | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, Arm64.Perm.rwx]
    | some c =>
      rcases c with ⟨perm, value⟩
      cases perm <;> simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, outside, Arm64.Perm.rwx]


private theorem aligned_link (p : Addr) (aligned : p.toNat % 2 = 0) : p &&& ~~~(1#64) = p := by
  have clear : p &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change p.toNat &&& (2 ^ 1 - 1) = 0
    exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans aligned
  calc
    p &&& ~~~(1#64) = (p &&& ~~~(1#64)) ||| (p &&& 1#64) := by rw [clear, BitVec.or_zero]
    _ = p &&& (~~~(1#64) ||| 1#64) := by rw [BitVec.and_or_distrib_left]
    _ = p := by rw [BitVec.not_or_self, BitVec.and_allOnes]

variable {base : Addr} {s u : CPU} (c : Invocation base s) (h : Handoff base s u)
include h

theorem Handoff.code_held (r : Piece) (j : Nat) (fit : j < byteLength ((pieces base).bytes r) + 2) :
    Fft.RISCV64.codeBytes u ((pieces base).address r + BitVec.ofNat 64 j) := by
  unfold Fft.RISCV64.codeBytes
  rw [h.pc]
  exact ⟨r,j,fit,rfl⟩

include c
theorem Handoff.code_cell (r : Piece) (j : Nat) (fit : j < byteLength ((pieces base).bytes r) + 2) :
    u.mem.cells ((pieces base).address r + BitVec.ofNat 64 j) =
      s.mem.cells ((pieces base).address r + BitVec.ofNat 64 j) :=
  h.fixed _ (h.code c _ (h.code_held r j fit))

theorem Handoff.byte (r : Piece) (j : Nat) (fit : j < byteLength ((pieces base).bytes r) + 2) :
    (ctx s u).entry.mem.read8 ((pieces base).address r + BitVec.ofNat 64 j) =
      s.mem.read8 ((pieces base).address r + BitVec.ofNat 64 j) :=
  (restricted_read8 _ _ _).trans (read8_of_cell _ (h.code_cell c r j fit))

variable (im : FftImage base s)
include im

theorem Handoff.loaded : Loaded (pieces base) u.mem := by
  constructor
  · intro r j fit
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (h.code_cell c r j (by omega)))).trans (im.code.bytes r j fit)
  · intro r j fit
    have same := h.code_cell c r j (by omega)
    dsimp only
    simp only [Arm64.Memory.perm,same]
    exact im.code.readOnly r j fit

theorem Handoff.clipped : Loaded (Fft.RISCV64.images (ctx s u).base) (ctx s u).entry.mem := by
  rw [h.context.1]
  change Loaded (pieces base) (restrictMem (fftScope s u) u.mem)
  constructor
  · intro r j fit
    exact (congrArg UInt8.ofBitVec (h.byte c r j (by omega))).trans (im.code.bytes r j fit)
  · intro r j fit
    dsimp only
    rw [scoped_write]
    have ro := (h.loaded c im).readOnly r j fit
    dsimp only at ro
    rw [ro,Bool.false_and]

theorem Handoff.placement (r : Piece) :
    ChunkCodePlacement ((pieces base).bytes r) ((pieces base).address r) u.mem :=
  ⟨(im.place r).window,(canExec_cells_eq _ _ _ _ (h.code_cell c r)).trans (im.place r).executable,
    (im.place r).packed⟩

theorem Handoff.executable (r : Piece) :
    (ctx s u).entry.mem.canExec ((pieces base).address r) (byteLength ((pieces base).bytes r) + 2) = true :=
  (restricted_exec (scope := fftScope s u) (m := u.mem) (p := (pieces base).address r)
    (n := byteLength ((pieces base).bytes r) + 2)
    (fun j hit => .inl (.inl (h.code_held r j hit)))).trans (h.placement c im r).executable

theorem Handoff.grants (r : Piece) :
    Crypto.Poly1305.RISCV64.CodeGrants ((pieces base).bytes r) ((pieces base).address r) (ctx s u).entry := by
  refine ⟨im.aligned r,?_⟩
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i hi
  exact (allPerm_true_iff _ _ _ _).mp (h.executable c im r) i (by omega)

theorem Handoff.ready : Fft.RISCV64.Ready (ctx s u) (ctx s u).entry := by
  refine ⟨h.layout c,h.mul_const c,h.pool_const c,?_,?_,?_,h.pool_read c,
    (h.pool_limbs c).trans im.modulusMatches,(h.inverse_word c).trans im.inverseMatches,
    h.clipped c im,?_,h.available c,h.writable c,?_,h.add_const c,h.sub_const c,?_,?_,?_,?_⟩
  · rw [h.pool_eq];exact im.poolAlign
  · rw [h.mul_eq];exact im.aligned .mul
  · rw [Fft.RISCV64.mulRegion,h.mul_eq];exact h.executable c im .mul
  · rw [h.context.1];exact h.grants c im .main
  · intro i
    rw [h.mul_eq]
    exact (h.byte c .mul (byteLength FrMul.riscvInstructions + i.val)
      (Nat.add_lt_add_left i.isLt _)).trans (im.mulSuffix i)
  · rw [Fft.RISCV64.addRegion,h.add_eq];exact h.executable c im .add
  · intro i
    rw [h.add_eq]
    exact (h.byte c .add (byteLength FrAdd.riscvInstructions + i.val)
      (Nat.add_lt_add_left i.isLt _)).trans (im.addSuffix i)
  · rw [Fft.RISCV64.subRegion,h.sub_eq];exact h.executable c im .sub
  · intro i
    rw [h.sub_eq]
    exact (h.byte c .sub (byteLength FrSub.riscvInstructions + i.val)
      (Nat.add_lt_add_left i.isLt _)).trans (im.subSuffix i)

omit c h im in
theorem reversal_region_eq (base : Addr) :
    reversalRegion base = Crypto.KzgBitReversal.RISCV64.codeRegion (reversalBase base) := by
  simp [reversalRegion, Crypto.KzgBitReversal.RISCV64.codeRegion, Crypto.KzgBitReversal.RISCV64.image_bytes]

theorem Handoff.rev : Fft.RISCV64.ReversalImage (ctx s u) := by
  refine ⟨?_,h.stride_const c,?_,h.stride_value c,h.stride_read c,?_⟩
  · rw [h.rev_eq,← reversal_region_eq];exact h.reverse_fixed c
  · rw [h.stride_eq];exact c.strideAlign
  · rw [h.rev_eq,← rev_address]
    exact h.grants c im .reversal

theorem Handoff.admission : Fft.RISCV64.Admission (ctx s u) := by
  refine ⟨h.ready c im,trivial,h.valid_inputs c,h.rev c im,⟨?_⟩⟩
  change u.reg 1#5 &&& ~~~(1#64) = u.reg 1#5
  rw [h.link]
  apply aligned_link
  have := c.wrapperAlign
  split
  · rw [BitVec.toNat_add]; change ((base.toNat + 74) % 2^64) % 2 = 0; omega
  · rw [BitVec.toNat_add]; change ((base.toNat + 68) % 2^64) % 2 = 0; omega

end Crypto.Kzg.CosetFft.RISCV64
