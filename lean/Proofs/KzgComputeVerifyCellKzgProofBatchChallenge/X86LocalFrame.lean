import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Metadata

set_option autoImplicit false
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

variable {b : Buffers} {q : Request} {s u : Cpu}

/-- The loop uses three stack words for m, n and the current position. -/
def locals (s : Cpu) : Region := ⟨s.regs.get .rsp,24⟩

structure LocalFrame (s : Cpu) (b : Buffers) : Prop where
  valid : (locals s).Valid
  apart : b.scratch.Disjoint (locals s)
  inputs : ∀ r ∈ b.shared, (locals s).Disjoint r

theorem saved_n (v : b.Ready q) (frame : LocalFrame s b)
    (dest : s.regs.get .r15 = b.request.base) :
    (firstPair s).readSize .q (s.regs.get .rsp + 8#64) =
      s.mem.readSize .q (s.regs.get .rsp + 8#64) := by
  have req := v.inside b.request (by simp)
  have keep (m : Arm64.Memory) (x : Val) (i : Nat) (fit : i + 8 ≤ b.request.bytes) :
      Same m (m.write64 (b.request.base + BitVec.ofNat 64 i) x) (locals s) := by
    apply write_away _ _ _ (regionSlice_valid b.request i 8 req.1 fit)
    intro p hp
    exact frame.apart p ⟨req.2 _ (regionSlice_inside b.request i 8 req.1 fit _ hp.1),hp.2⟩
  have first : Same (byteView s.mem)
      ((byteView s.mem).write64 b.request.base (s.mem.readSize .q (s.regs.get .rsp))) (locals s) := by
    simpa using keep (byteView s.mem) (s.mem.readSize .q (s.regs.get .rsp)) 0 (by change 0+8 ≤ 56;decide)
  have both := first.trans (keep _ (b.request.base+2288#64) 8 (by change 8+8 ≤ 56;decide))
  rw [firstPair,byteView_read64,byteView_write64,byteView_write64,dest,byteView_read64 s.mem (s.regs.get .rsp + 8#64)]
  exact both.word frame.valid 8 (by change 8+8 ≤ 24;decide)

theorem Placed.start (a : Placed s u b q) (v : b.Ready q) (frame : LocalFrame s b)
    (p : b.Payload q (byteView s.mem)) :
    b.Payload q (byteView u.mem) ∧ b.Built q (byteView u.mem) 0 ∧
    u.mem.readSize .q (u.regs.get .rsp + 16#64) = 0 := by
  obtain ⟨raw,head⟩ := v.installed p
  have valid := regionSlice_valid (locals s) 16 8 frame.valid (by change 16+8 ≤ 24; decide)
  have part := regionSlice_inside (locals s) 16 8 frame.valid (by change 16+8 ≤ 24; decide)
  let m := b.install q (byteView s.mem)
  have keep (r : Region) (disjoint : (locals s).Disjoint r) :
      Same m (byteView u.mem) r := by
    rw [a.memory]
    exact write_away m _ _ valid (fun x hx => disjoint x ⟨part x hx.1,hx.2⟩)
  have saved (r : Region) (inside : ∀ x, r.Contains x → b.scratch.Contains x) :
      Same m (byteView u.mem) r :=
    keep r (fun x hx => frame.apart x ⟨inside x hx.2,hx.1⟩)
  refine ⟨raw.transport v.toValid (fun r hit => keep r (frame.inputs r hit)),
    head.move v (saved _ (v.inside _ (by simp)).2) (saved _ (v.inside _ (by simp)).2),?_⟩
  rw [a.stack,byteView_read64,a.memory,stored]

#print axioms saved_n
#print axioms Placed.start
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
