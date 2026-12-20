import Proofs.KzgVerifyBlobKzgProofBatch.X86Reduction
import Proofs.KzgVerifyBlobKzgProofBatch.X86RandomPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reduction
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Transcript (Message digest randomSlot request Randomized)
open Crypto.Kzg.BatchImages.Workspace (Ready)
open Crypto.Kzg.FrFromDigest (digestAt)

def target (ctx : Context) := Dispatch.target ctx.profile (RandomArgs.call true ctx.adx) ctx.base
def link (ctx : Context) := Dispatch.link 5 (RandomArgs.call true ctx.adx) ctx.base
def entry (ctx : Context) (s : Cpu) :=
  RandomArgs.launch true ctx.adx ctx.profile ctx.base s
def front (ctx : Context) (s : Cpu) :=
  RandomArgs.fullLog true ctx.adx ctx.profile s

structure Setup (dest : Address) (ctx : Context) (r : Region) (n : Nat) (s e : Cpu) where
  start : RandomArgs.Start true r n ctx.profile ctx.base ctx.adx ctx.auth s
  call : Grant dest e
  authority : call.callee.authority = ctx.auth
  away : (Crypto.Kzg.FrFromDigest.X86_64.ownedStack e).Disjoint r

abbrev Site (ctx : Context) (r : Region) (n : Nat) (s : Cpu) := Setup (target ctx) ctx r n s (entry ctx s)

variable {ctx : Context} {s t u z : Cpu} {v : Input} {r : Region} {n : Nat}
  {a : Batch} {l k : Log}

theorem Site.keeps (h : Site ctx r n s) (p : Address) (hit : r.Contains p) :
    (byteView (entry ctx s).mem).cells p = (byteView s.mem).cells p := by
  unfold entry
  rw [h.start.enter.2.2.2.2.2.2.1,Crypto.X86_64.byteView_write64]
  exact BlsPairingCheck.outside_store _ _ h.start.safe p (fun bad => h.start.free p ⟨bad,hit⟩)

private theorem same_digest {m t : Mem} (p : Region) (valid : p.Valid) (len : p.bytes = 32)
    (same : ∀ q, p.Contains q → (byteView m).cells q = (byteView t).cells q) :
    digestAt (byteView m) p.base = digestAt (byteView t) p.base := by
  apply Vector.ext
  intro i hi
  let q := p.base + BitVec.ofNat 64 i
  have hit : p.Contains q :=
    Crypto.ARM64.Imported.caller_region_contains_offset _ valid i (by rw [len]; exact hi)
  have read : m.read q = t.read q := by
    have kept := same q hit
    change some (_,m.read q) = some (_,t.read q) at kept
    exact congrArg Prod.snd (Option.some.inj kept)
  simpa [digestAt,_root_.AES128GHASH.RV64.octets,q] using congrArg UInt8.ofBitVec read

theorem Site.keeps_digest (h : Site ctx r n s) (msg : Message r n a) :
    digestAt (byteView (entry ctx s).mem) (digest r n).base = digestAt (byteView s.mem) (digest r n).base := by
  exact same_digest (digest r n) msg.hash.valid rfl (fun p hit => h.keeps p (msg.hash.inside p hit))

structure Complete (v : Input) (a : Batch) (h : Site ctx r v.blobs.size s)
    (headLog : Events) (body : Log) (u : Cpu) : Prop where
  path : Crypto.X86_64.Linked.LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base) ctx.auth s headLog (entry ctx s)
  count : headLog.length = 3
  run : Run h.call body u
  bound : body.length ≤ Crypto.Kzg.FrFromDigest.X86_64.stepBound
  pc : u.rip = link ctx
  stack : PointArgs.sp u = PointArgs.sp s
  result : Randomized v r (byteView u.mem) a

theorem Site.finish (h : Site ctx r v.blobs.size s) (msg : Message r v.blobs.size a)
    (ready : Ready r v.capacity v.blobs.size)
    (rows : Rows v r (byteView s.mem) v.blobs.size a)
    (hash : digestAt (byteView s.mem) (digest r v.blobs.size).base = (Crypto.Reference.sha256 (request a)).2)
    (ran : Run h.call l u) : Complete v a h (front ctx s) l u := by
  obtain ⟨path,_,ret,src,dst,sp,_⟩ := h.start.enter
  obtain ⟨pc,stack,value⟩ := ran.result
  simp only [RandomArgs.source,RandomArgs.destination,if_true] at src dst
  have inp : (entry ctx s).regs.get .rdi = (digest r v.blobs.size).base := src
  have out : (entry ctx s).regs.get .rsi = (randomSlot r).base := dst
  refine ⟨path,rfl,ran,ran.bound,pc.trans ret,?_,?_⟩
  · rw [stack,entry,sp];bv_omega
  · apply Transcript.finish ready rows msg hash
    · intro q hit away
      exact (ran.writes out h.away q hit away).trans (h.keeps q hit)
    · rw [inp,out,h.keeps_digest msg] at value
      exact value

#print axioms Site.keeps
#print axioms Site.keeps_digest
#print axioms Site.finish
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Reduction
