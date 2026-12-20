import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSerializeFrame

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Addr Reg Instruction Width)
open Crypto.BlsXmd.RISCV64 (ins lift add li)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.AES128CTR.RISCV64.Op (core)


structure Fixed (s u : CPU) : Prop where
  cfg : u.reg 9 = s.reg 9
  blobs : u.reg 18 = s.reg 18
  keys : u.reg 19 = s.reg 19
  proofs : u.reg 20 = s.reg 20
  scratch : u.reg 21 = s.reg 21
  out : u.reg 22 = s.reg 22
  count : u.reg 23 = s.reg 23
  cg : u.reg 25 = s.reg 25
  pg : u.reg 26 = s.reg 26
  zs : u.reg 27 = s.reg 27
  ys : u.reg 8 = s.reg 8

theorem Fixed.trans {s t u : CPU} (a : Fixed s t) (b : Fixed t u) : Fixed s u :=
  ⟨b.cfg.trans a.cfg,
    b.blobs.trans a.blobs,
    b.keys.trans a.keys,
    b.proofs.trans a.proofs,
    b.scratch.trans a.scratch,
    b.out.trans a.out,
    b.count.trans a.count,
    b.cg.trans a.cg,
    b.pg.trans a.pg,
    b.zs.trans a.zs,
    b.ys.trans a.ys⟩

theorem Preserves.baseRegs {s u : CPU} (a : Preserves s u) : Fixed s u :=
  ⟨a.cfg, a.blobs, a.keys, a.proofs, a.scratch, a.out, a.count, a.cg, a.pg, a.zs, a.ys⟩

namespace Copy.Setup

theorem fixed (proof : Bool) (s : CPU) :
    Fixed s (execute (ops proof) s) := by
  cases proof <;> constructor <;> simp (config := {decide := true}) [execute,ops,
    add,li,ins,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.advance,CPU.put,CPU.reg]

end Copy.Setup

namespace Records
open Crypto.BlsMillerLoop (Stack)
open Copy.Setup (out prepared)
variable {ctx : Context} {r : PointRow} {s u : CPU} {xs : Events}

theorem Transfer.fixed (h : Transfer ctx r s xs u) : Fixed s u := by
  rw [h.done]
  obtain ⟨_,start,_⟩ := h.entry.enter
  have done := start.prefix_copy h.valid (show 6 ≤ 6 from le_rfl)
  have same := done.preserved
  have front : Fixed s (prepared r s) := Copy.Setup.fixed _ _
  exact ⟨(same 9#5 (by decide) (by decide) (by decide) (by decide)).trans front.cfg,
    (same 18#5 (by decide) (by decide) (by decide) (by decide)).trans front.blobs,
    (same 19#5 (by decide) (by decide) (by decide) (by decide)).trans front.keys,
    (same 20#5 (by decide) (by decide) (by decide) (by decide)).trans front.proofs,
    (same 21#5 (by decide) (by decide) (by decide) (by decide)).trans front.scratch,
    (same 22#5 (by decide) (by decide) (by decide) (by decide)).trans front.out,
    (same 23#5 (by decide) (by decide) (by decide) (by decide)).trans front.count,
    (same 25#5 (by decide) (by decide) (by decide) (by decide)).trans front.cg,
    (same 26#5 (by decide) (by decide) (by decide) (by decide)).trans front.pg,
    (same 27#5 (by decide) (by decide) (by decide) (by decide)).trans front.zs,
    (same 8#5 (by decide) (by decide) (by decide) (by decide)).trans front.ys⟩

theorem Transfer.effect (h : Transfer ctx r s xs u)
    {l : Caller.Layout} {v : Input} {k : Stack}
    (space : Caller.Space l v k) (work : r.scratch = l.scratch v) :
    Caller.Effect l v k s.mem u.mem := by
  have area := Transcript.usable h.valid
  rw [work] at area
  apply space.slot (Nat.zero_le _) area
  intro q _ _ miss
  rw [← work] at miss
  have away : 48 ≤ (q - (Transcript.dest r).base).toNat :=
    Crypto.ARM64.Imported.caller_outside_delta _ (Transcript.usable h.valid).valid q miss
  rw [h.done]
  obtain ⟨_,start,ram⟩ := h.entry.enter
  have done := start.prefix_copy h.valid (show 6 ≤ 6 from le_rfl)
  rw [out,done.memory,ram,start.dst]
  exact Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ 6 _ away

#print axioms Fixed.trans
#print axioms Preserves.baseRegs
#print axioms Copy.Setup.fixed
#print axioms Transfer.fixed
#print axioms Transfer.effect
end Records
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64
