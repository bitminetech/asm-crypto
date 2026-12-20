import Proofs.KzgVerifyBlobKzgProofBatch.X86SerializeFrame

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 28000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.Kzg.CellChallenge.X86_64 (countLoad count_load eventsFor observes)
open Crypto.Kzg.BatchImages.X86_64 (record rd)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open PointArgs (index sp src)
open Calculate (add_step)
open private mul_step from Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs


structure Fixed (s u : Cpu) : Prop where
  cfg : u.regs.get .rbx = s.regs.get .rbx
  blobs : u.regs.get .rbp = s.regs.get .rbp
  keys : u.regs.get .r12 = s.regs.get .r12
  scratch : u.regs.get .r14 = s.regs.get .r14
  out : u.regs.get .r15 = s.regs.get .r15
  count : u.regs.get .r13 = s.regs.get .r13

theorem Fixed.trans {s t u : Cpu} (a : Fixed s t) (b : Fixed t u) : Fixed s u :=
  ⟨b.cfg.trans a.cfg,
    b.blobs.trans a.blobs,
    b.keys.trans a.keys,
    b.scratch.trans a.scratch,
    b.out.trans a.out,
    b.count.trans a.count⟩

theorem Preserves.baseRegs {s u : Cpu} (a : Preserves s u) : Fixed s u :=
  ⟨a.cfg, a.blobs, a.keys, a.scratch, a.out, a.count⟩

namespace Copy.Setup

theorem fixed (proof : Bool) (s : Cpu) (live : s.ms = none) :
    Fixed s (execute (ops proof) s) := by
  cases proof <;> simp only [ops,execute,Bool.false_eq_true,if_true,if_false,
    List.cons_append,List.nil_append,List.foldl_cons,List.foldl_nil]
  case' true => rw [load_word_effect _ _ _ _ _ live]
  all_goals rw [mul_step _ .rsi _ _ (by exact live),add_step _ .rsi _ _ (by exact live) rfl,
    load_word_effect _ _ _ _ _ (by exact live)]
  case' true => rw [add_step _ .rdi _ _ (by exact live) rfl]
  all_goals rw [count_load _ _ (by exact live)]
  all_goals constructor <;> rfl

end Copy.Setup

namespace Records
open Crypto.BlsMillerLoop (Stack)
open Crypto.X86_64 (byteView)
open Copy.Setup (out prepared)
variable {ctx : Context} {r : PointRow} {s u : Cpu} {xs : Events}

theorem Transfer.fixed (h : Transfer ctx r s xs u) : Fixed s u := by
  rw [h.done]
  obtain ⟨_,start,_,_⟩ := h.entry.enter
  have done := (start.run h.valid).2.1
  have same := done.other
  have front : Fixed s (prepared r s) := Copy.Setup.fixed _ _ h.entry.live
  exact ⟨(same .rbx (by decide) (by decide) (by decide)).trans front.cfg,
    (same .rbp (by decide) (by decide) (by decide)).trans front.blobs,
    (same .r12 (by decide) (by decide) (by decide)).trans front.keys,
    (same .r14 (by decide) (by decide) (by decide)).trans front.scratch,
    (same .r15 (by decide) (by decide) (by decide)).trans front.out,
    (same .r13 (by decide) (by decide) (by decide)).trans front.count⟩

theorem Transfer.effect (h : Transfer ctx r s xs u)
    {l : Caller.Layout} {v : Input} {k : Stack}
    (space : Caller.Space l v k) (work : r.scratch = l.scratch v) :
    Caller.Effect l v k (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView u.mem) := by
  have area := Transcript.usable h.valid
  rw [work] at area
  apply space.slot (Nat.zero_le _) area
  intro q _ _ miss
  rw [← work] at miss
  have away : 48 ≤ (q - (Transcript.dest r).base).toNat :=
    Crypto.ARM64.Imported.caller_outside_delta _ (Transcript.usable h.valid).valid q miss
  rw [h.done]
  obtain ⟨_,start,_,ram⟩ := h.entry.enter
  have done := (start.run h.valid).2.1
  rw [← start.dst] at away
  rw [← ram]
  exact congrArg (fun b => some (none,b)) (done.frame q away)

#print axioms Fixed.trans
#print axioms Preserves.baseRegs
#print axioms Copy.Setup.fixed
#print axioms Transfer.fixed
#print axioms Transfer.effect
end Records
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64
