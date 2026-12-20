import Proofs.KzgVerifyBlobKzgProofBatch.X86TranscriptTransfer

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open EthLib.Cryptography.Kzg (Bytes48)
open Copy.Setup (Entry out)
open Transcript (Turn)

structure RowLog where
  key : Events
  pointArgs : Events
  point : Events
  valueArgs : Events
  value : Events
  proof : Events

def argLength (_y : Bool) : Nat := 6
def RowLog.duration (log : RowLog) := log.key.length + log.pointArgs.length + log.point.length +
  log.valueArgs.length + log.value.length + log.proof.length

structure Body (ctx : Context) (l : BlobRow) (cs ps : Region) (c b : Bytes48) (s : Cpu)
    (time : Nat) (log : RowLog) (f : Cpu) : Prop where
  key : (l.point cs false).read (byteView s.mem) = c
  path : ∃ t u w,
    Transfer ctx (l.point cs false) s log.key t ∧
    Leg ctx l false t (time + log.key.length + argLength false) log.pointArgs log.point u ∧
    Leg ctx l true u (time + log.key.length + log.pointArgs.length + log.point.length + argLength true)
      log.valueArgs log.value w ∧
    (l.point ps true).read (byteView w.mem) = b ∧
    Transfer ctx (l.point ps true) w log.proof f

variable {ctx : Context} {l : BlobRow} {s t f : Cpu} {cs ps : Region} {c b : Bytes48}
    {time : Nat} {log : RowLog}

theorem Body.result (h : Body ctx l cs ps c b s time log f) :
    Turn l.scratch l.count l.index c b (byteView s.mem) (byteView f.mem) ∧ PointArgs.sp f = PointArgs.sp s := by
  obtain ⟨t,u,w,key,z,y,proof,last⟩ := h.path
  refine ⟨?_,last.result.2.1.trans (y.result.2.1.trans (z.result.2.1.trans key.result.2.1))⟩
  rw [← h.key,← proof]
  exact Turn.of_calls key.result.1 z.result.1 y.result.1 last.result.1

def afterKey (l : BlobRow) (cs : Region) (s : Cpu) := out (l.point cs false) s

structure Sites (ctx : Context) (l : BlobRow) (cs ps : Region) (c b : Bytes48) (s : Cpu) where
  valid : l.Valid
  first : (l.point cs false).Valid
  finalCopy : (l.point ps true).Valid
  key : (l.point cs false).read (byteView s.mem) = c
  entry : Entry (l.point cs false) ctx.adx ctx.profile ctx.base ctx.auth s
  point : Call ctx l false (afterKey l cs s)
  value : ∀ {i xs es u}, Leg ctx l false (afterKey l cs s) i xs es u → Call ctx l true u
  finish : ∀ {i j xs es ys fs u w}, Leg ctx l false (afterKey l cs s) i xs es u →
    Leg ctx l true u j ys fs w →
    (l.point ps true).read (byteView w.mem) = b ∧ Entry (l.point ps true) ctx.adx ctx.profile ctx.base ctx.auth w

theorem Sites.pair (h : Sites ctx l cs ps c b s) (g : Sites ctx l cs ps c b t)
    (stack : PointArgs.sp s = PointArgs.sp t) (tick : Nat) :
    ∃ log u w, Body ctx l cs ps c b s tick log u ∧ Body ctx l cs ps c b t tick log w := by
  obtain ⟨front,key,key'⟩ := transfer_pair (ctx := ctx) h.first h.entry g.entry stack
  have sp₁ := key.result.2.1.trans (stack.trans key'.result.2.1.symm)
  obtain ⟨xs,es,a,a',z,z'⟩ := h.point.pair g.point h.valid sp₁ (tick + front.length + argLength false)
  have sp₂ := z.result.2.1.trans (sp₁.trans z'.result.2.1.symm)
  obtain ⟨ys,fs,d,d',y,y'⟩ := (h.value z).pair (g.value z') h.valid sp₂
    (tick + front.length + xs.length + es.length + argLength true)
  have sp₃ := y.result.2.1.trans (sp₂.trans y'.result.2.1.symm)
  obtain ⟨b₁,last⟩ := h.finish z y
  obtain ⟨b₂,last'⟩ := g.finish z' y'
  obtain ⟨back,left,right⟩ := transfer_pair (ctx := ctx) h.finalCopy last last' sp₃
  exact ⟨⟨front,xs,es,ys,fs,back⟩,_,_,⟨h.key,_,_,_,key,z,y,b₁,left⟩,
    ⟨g.key,_,_,_,key',z',y',b₂,right⟩⟩


def rowBound := 120 + 2*Crypto.Kzg.FrToBytes.X86_64.stepBound

theorem Body.bound (h : Body ctx l cs ps c b s time log f) : log.duration ≤ rowBound := by
  obtain ⟨t,u,w,key,z,y,_,last⟩ := h.path
  have front : log.key.length = 53 := key.length
  have back : log.proof.length = 55 := last.length
  have a := z.result.2.2.2
  have b := y.result.2.2.2
  rw [RowLog.duration,front,back,z.1,y.1,rowBound]
  omega

#print axioms Body.bound
#print axioms Body.result
#print axioms Sites.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
