import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCopyReplay

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Addr Access Width)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.AES128CTR.RISCV64 (observations DataGrants)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)
open PointArgs (Path)

structure Start (r : PointRow) (p : Placement) (base : Addr) (s : CPU) : Prop where
  profile : p ∈ riscvShaCalls
  code : Placed.Installed p base s
  exec : CodeGrants (Calls.bytes p) base s
  pc : s.pc = base + BitVec.ofNat 64 (off r.proof)
  src : s.reg 14#5 = r.source.base
  dst : s.reg 24#5 = (Transcript.dest r).base
  count : s.reg 15#5 = 48#64
  reads : ∀ i < 6, s.mem.canRead (s.reg 14#5 + BitVec.ofNat 64 (8 * i)) 8 = true
  writes : ∀ i < 6, s.mem.canWrite (s.reg 24#5 + BitVec.ofNat 64 (8 * i)) 8 = true

variable {r : PointRow} {p : Placement} {base : Addr} {s t : CPU}

def log (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n+1 => log s n ++ observations ops (copies s n)

theorem Start.prefix_copy (h : Start r p base s) (v : r.Valid) {n : Nat} (le : n ≤ 6) :
    CopyPrefix s (copies s n) 6 n := by
  have sep := Transcript.apart v
  rw [← h.src,← h.dst] at sep
  exact copy_prefix s 6 n (by decide) (by decide) le h.count sep

theorem Start.trace (h : Start r p base s) (g : Start r p base t) (v : r.Valid)
    (n : Nat) (le : n ≤ 6) : log s n = log t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := h.prefix_copy v (n := n) (by omega)
    have b := g.prefix_copy v (n := n) (by omega)
    rw [log,log,ih (by omega)]
    exact congrArg (_ ++ ·) (same _ _ (by rw [a.pc,b.pc,h.pc,g.pc])
      (by rw [a.source,b.source,h.src,g.src]) (by rw [a.dest,b.dest,h.dst,g.dst]))

theorem Start.path (h : Start r p base s) (v : r.Valid) (n : Nat) (le : n ≤ 6) :
    Path p base s (log s n) (copies s n) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have prior := ih (by omega)
    have a := h.prefix_copy v (n := n) (by omega)
    have pc : (copies s n).pc = base + BitVec.ofNat 64 (off r.proof) := by
      rw [a.pc,if_neg (by omega),h.pc];simp
    have data : DataGrants ops (copies s n) := by
      apply grants
      · rw [a.source,a.memory]
        simp only [Access.permitted,Width.bytes,Bool.and_eq_true,beq_iff_eq]
        refine ⟨?_,writeWords_canRead _ _ _ _ _ _ (h.reads n (by omega))⟩
        rw [h.src,BitVec.toNat_add,BitVec.toNat_ofNat]
        have := v.source_info.2.1
        omega
      · rw [a.dest,a.memory]
        simp only [Access.permitted,Width.bytes,Bool.and_eq_true,beq_iff_eq,writeWords_canWrite]
        refine ⟨?_,h.writes n (by omega)⟩
        rw [h.dst,BitVec.toNat_add,BitVec.toNat_ofNat]
        have aligned : (Transcript.dest r).base.toNat % 8 = 0 := (Transcript.usable v).aligned
        omega
    obtain ⟨code,exec⟩ := Placed.keeps_code prior h.code h.exec
    have step := Placed.fragment_replay (linked _ h.profile) pc code exec data
    exact prior.append step

theorem Start.run (h : Start r p base s) (v : r.Valid) :
    Path p base s (log s 6) (copies s 6) ∧ CopyPrefix s (copies s 6) 6 6 ∧
    Transcript.Copied r s.mem (copies s 6).mem :=
  ⟨h.path v 6 le_rfl,h.prefix_copy v le_rfl,copied s v h.count h.src h.dst⟩

#print axioms Start.prefix_copy
#print axioms Start.trace
#print axioms Start.path
#print axioms Start.run
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Copy
