import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Capture
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86LocalFrame

set_option autoImplicit false
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

variable {b : Buffers} {q : Request} {s u : Cpu}

theorem store_local (m : Arm64.Memory) (v : Val) (valid : (locals s).Valid)
    (i : Nat) (fit : i + 8 ≤ 24) (r : Region) (away : (locals s).Disjoint r) :
    Same m (m.write64 (s.regs.get .rsp + BitVec.ofNat 64 i) v) r := by
  apply write_away _ _ _ (regionSlice_valid (locals s) i 8 valid fit)
  intro p h
  exact away p ⟨regionSlice_inside (locals s) i 8 valid fit p h.1,h.2⟩

theorem keepFirst_away (valid : (locals s).Valid) (r : Region) (away : (locals s).Disjoint r) :
    Same (byteView s.mem) (byteView (keepFirst s)) r := by
  rw [keepFirst,byteView_write64]
  simpa using store_local (byteView s.mem) (firstCount s) valid 0 (by decide) r away

theorem keepBoth_away (c : Captured s u) (valid : (locals s).Valid)
    (r : Region) (away : (locals s).Disjoint r) :
    Same (byteView s.mem) (byteView u.mem) r := by
  rw [c.memory,keepBoth,byteView_write64]
  exact (keepFirst_away valid r away).trans
    (store_local _ _ valid 8 (by decide) r away)

theorem Captured.read_counts (c : Captured s u) (v : b.Valid q) (f : LocalFrame s b)
    (h : b.Headers q (byteView s.mem)) (a : s.regs.get .rdi = b.commitments.region.base)
    (d : s.regs.get .rsi = b.commitmentIndices.region.base) :
    firstCount s = BitVec.ofNat 64 q.m ∧ secondCount s = BitVec.ofNat 64 q.n ∧
    u.mem.readSize .q (u.regs.get .rsp) = BitVec.ofNat 64 q.m ∧
    u.mem.readSize .q (u.regs.get .rsp + 8#64) = BitVec.ofNat 64 q.n := by
  have m : firstCount s = BitVec.ofNat 64 q.m := by
    rw [firstCount,a,byteView_read64]
    exact h.commitments.2.2
  have n : secondCount s = BitVec.ofNat 64 q.n := by
    rw [secondCount,d,byteView_read64]
    exact (h.commitmentIndices.transport v.commitmentIndices
      (keepFirst_away f.valid _ (f.inputs _ (by simp [Buffers.shared])))).2.2
  refine ⟨m,n,?_,?_⟩
  · have sep := regionSlices_disjoint (locals s) 0 8 8 8 f.valid (by decide)
      (by change 8 + 8 ≤ 24; decide)
    have keep := write_away (byteView (keepFirst s)) _ (secondCount s)
      (regionSlice_valid (locals s) 8 8 f.valid (by change 8 + 8 ≤ 24; decide))
      (r := regionSlice (locals s) 0 8) (fun p hit => sep p ⟨hit.2,hit.1⟩)
    have stable := keep.first (regionSlice_valid (locals s) 0 8 f.valid
      (by change 0 + 8 ≤ 24; decide)) (by exact Nat.le_refl _)
    simp only [regionSlice,locals,BitVec.add_zero] at stable
    rw [c.stack,c.memory,byteView_read64,keepBoth,byteView_write64,stable,keepFirst,
      byteView_write64,stored,m]
  · rw [c.stack,c.memory,byteView_read64,keepBoth,byteView_write64,stored,n]

theorem Captured.inputs (c : Captured s u) (v : b.Valid q) (f : LocalFrame s b)
    (h : b.Headers q (byteView s.mem)) (p : b.Payload q (byteView s.mem)) :
    b.Headers q (byteView u.mem) ∧ b.Payload q (byteView u.mem) := by
  have same : b.InputsKept (byteView s.mem) (byteView u.mem) :=
    fun r hr => keepBoth_away c f.valid r (f.inputs r hr)
  exact ⟨h.transport v same (keepBoth_away c f.valid _ (fun x hx => f.apart x ⟨hx.2,hx.1⟩)),
    p.transport v same⟩

#print axioms Captured.read_counts
#print axioms Captured.inputs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
