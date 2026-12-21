import Proofs.KzgVerifyCellKzgProofBatch.X86ChallengeTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
open Blocks (Context)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open X86
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

def call : CellRoutine.Call := ⟨800,"crypto_kzg_cell_challenge",-1024⟩
def launch (c : Context) (s : Cpu) := Calls.entered call c.base (cpu s)
def log (_c : Context) (s : Cpu) :=
  events s ++ [((cpu s).rip,Calls.call call,Calls.callPush (cpu s))]

theorem member (adx : Bool) : call ∈ Calls.calls adx .verify := by
  cases adx <;> decide +kernel

structure Launch (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix)
    (ys : List CosetEvals) (ps : List KZGProof) (s : Cpu) : Prop extends Start c l v t p ys ps s where
  target : canonical (CellRoutine.target call c.base) = true
  push : PermittedAccesses c.auth (cpu s) (Calls.call call) (Calls.callPush (cpu s))

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

theorem Launch.run (h : Launch c l v u p ys ps s) : Path c s (log c s) (launch c s) := by
  have image := h.path.keeps_code c.text h.done.image
  have live := h.effect.1.2.2.2.2.2.2.2.trans h.done.live
  have tail := Placed.call_replay (base := c.base) (cpu s) (member c.adx)
    h.effect.2.2.1 image live h.target h.push
  exact h.path.append (lift tail)

theorem Launch.pair (h : Launch c l v u p ys ps s) (g : Launch c l v w p ys ps t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ xs, Path c s xs (launch c s) ∧ Path c t xs (launch c t) ∧ xs.length = 19 := by
  have eq : log c s = log c t := by
    rw [log,log,h.trace g.toStart sp,h.effect.2.2.1,g.effect.2.2.1,Calls.callPush,Calls.callPush,
      h.effect.1.1,g.effect.1.1,sp]
  exact ⟨_,h.run,eq.symm ▸ g.run,rfl⟩

#print axioms member
#print axioms Launch.run
#print axioms Launch.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Challenge
