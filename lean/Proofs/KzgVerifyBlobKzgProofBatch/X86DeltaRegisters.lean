import Proofs.KzgVerifyBlobKzgProofBatch.X86TailFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.DeltaArgs
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord leaWord)

open Calculate (add_step shift)
open private scale_step from Proofs.KzgVerifyBlobKzgProofBatch.X86CalcArgs
open Crypto.Poly1305.X86_64 (load_word_effect lea_word_effect)

theorem held (first : Bool) (p : Placement) (base : BitVec 64) (s : Cpu) (live : s.ms = none) :
    Tail.Held s (launch first p base s) := by
  cases first <;> simp only [launch,Calls.entered,execute,ops,plus,List.foldl_cons,
    List.foldl_nil,Bool.false_eq_true,if_false,if_true]
  case' true => rw [scale_step _ .rax _ live (by decide)]
  all_goals simp (disch := first | exact live | decide | rfl) only [load_word_effect,
    lea_word_effect,add_step]
  all_goals refine ⟨?_⟩
  all_goals constructor <;> simp (config := {decide := true}) [Regs.get_set_ne]

#print axioms held
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.DeltaArgs

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Delta
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Tail (Held Passed)
open Differences (neg scalar)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.VerifyImpl.X86_64.Stages (NegSite CanonSite)
open Crypto.Kzg.FrCanonical.X86_64 (wideStack outputRegion)
open Crypto.Kzg.G1Fft.X86_64.Session.Canonical (Serial)
variable {row : Values} {cap : Nat} {trace : PrepTrace}

theorem Front.registers (h : Front ctx (l.scratch v) v.blobs.size i p s) : Held s h.cpu := by
  rw [h.actual]
  exact DeltaArgs.held _ _ _ _ h.start.live

theorem Front.stack (h : Front ctx (l.scratch v) v.blobs.size i p s) (d : Tail.Current l v caller s) :
    h.cpu.regs.get .rsp = (frame caller).child :=
  d.child h.enter.2.2.2.2.2.1

theorem Front.effect (h : Front ctx (l.scratch v) v.blobs.size i p s) (d : Tail.Current l v caller s) (space : Caller.Space l v (frame caller)) :
    Caller.Effect l v (frame caller) (Crypto.X86_64.byteView s.mem) (Crypto.X86_64.byteView h.cpu.mem) := by
  rw [h.actual,entry,h.start.enter.2.2.2.2.2.2.1,byteView_write64,PointArgs.sp,d.stack]
  have same := fun q => BlsPairingCheck.outside_store (byteView s.mem)
    (Dispatch.link 5 (DeltaArgs.call p) ctx.base) space.link q
  exact ⟨fun q hq => same q (fun bad => space.linkScratch q ⟨bad,space.valid.header_in q hq⟩),
    fun q _ away _ => same q away⟩

#print axioms Front.registers
#print axioms Front.stack
#print axioms Front.effect
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Delta
