import Proofs.KzgVerifyBlobKzgProofBatch.X86LoopAccess
import Proofs.BlsPairingCheck.Write

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 130000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (replay_observes CodeAuthority observations)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64.FieldReplay (Replay loaded)


open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor)

open Crypto.HMACSHA256.X86_64 (rangeEvents)

structure Guard (l : Loop) (p : Placement) (base : BitVec 64) (i n : Nat)
    (adx : Bool) (a : Authority) (s : Cpu) : Prop where
  profile : p ∈ Calls.profiles adx
  pc : s.rip = base + BitVec.ofNat 64 (x86Site l).offset
  row : (index s).toNat = i
  count : (s.regs.get .r13).toNat = n
  code : loaded (Calls.bytes adx p) base s
  entry : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes adx p) base a
  data : Counter a s
  live : s.ms = none
  canonicalPC : canonical (s.rip + (x86Site l).exitDelta) = true

section
variable {l : Loop} {p : Placement} {base : BitVec 64} {i n : Nat} {adx : Bool} {a b : Authority} {s t : Cpu}

theorem Guard.run (h : Guard l p base i n adx a s) :
    LinkedReplay (Block.family (Calls.bytes adx p) base) a s (eventsFor (test l) s) (execute (test l) s) :=
  placed_test adx l base s a h.profile h.pc h.code h.entry
    (ready_guard l h.profile h.entry h.pc h.live h.data)

theorem Guard.pair (h : Guard l p base i n adx a s) (g : Guard l p base i n adx b t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ es, LinkedReplay (Block.family (Calls.bytes adx p) base) a s es (execute (test l) s) ∧
      LinkedReplay (Block.family (Calls.bytes adx p) base) b t es (execute (test l) t) := by
  have traces := public_logs l s t h.live g.live (h.pc.trans g.pc.symm) stack
  have right := g.run
  rw [← traces.1] at right
  exact ⟨_,h.run,right⟩

theorem Guard.state (h : Guard l p base i n adx a s) :
    let t := execute (test l) s
    t.rip = (if i < n then base + BitVec.ofNat 64 (x86Site l).offset + body l
      else base + BitVec.ofNat 64 (x86Site l).stop) ∧
    t.regs.get .rsp = s.regs.get .rsp ∧ t.mem = s.mem ∧ t.regs.get .r13 = s.regs.get .r13 ∧ index t = index s :=
  guard_state l h.pc h.row h.count h.live h.canonicalPC

#print axioms Guard.run
#print axioms Guard.pair
#print axioms Guard.state
end

structure Back (l : Loop) (p : Placement) (base : BitVec 64) (i n : Nat)
    (adx : Bool) (a : Authority) (s : Cpu) : Prop where
  profile : p ∈ Calls.profiles adx
  pc : s.rip = base + BitVec.ofNat 64 (x86Site l).backOffset
  row : (index s).toNat = i
  count : (s.regs.get .r13).toNat = n
  code : loaded (Calls.bytes adx p) base s
  entry : Crypto.X86_64.Linked.CodeAuthority (Calls.bytes adx p) base a
  data : Counter a s
  live : s.ms = none
  canonicalPC : canonical (s.rip + (x86Site l).backDelta) = true

section
variable {l : Loop} {p : Placement} {base : BitVec 64} {i n : Nat} {adx : Bool} {a b : Authority} {s t : Cpu}

theorem Back.run (h : Back l p base i n adx a s) :
    LinkedReplay (Block.family (Calls.bytes adx p) base) a s (eventsFor (back l) s) (execute (back l) s) :=
  placed_back adx l base s a h.profile h.pc h.code h.entry
    (ready_back l h.profile h.entry h.pc h.live h.data)

theorem Back.pair (h : Back l p base i n adx a s) (g : Back l p base i n adx b t)
    (stack : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ es, LinkedReplay (Block.family (Calls.bytes adx p) base) a s es (execute (back l) s) ∧
      LinkedReplay (Block.family (Calls.bytes adx p) base) b t es (execute (back l) t) := by
  have traces := public_logs l s t h.live g.live (h.pc.trans g.pc.symm) stack
  have right := g.run
  rw [← traces.2] at right
  exact ⟨_,h.run,right⟩

theorem Back.state (h : Back l p base i n adx a s) (lt : i < n) :
    let t := execute (back l) s
    t.rip = base + BitVec.ofNat 64 (x86Site l).offset ∧ t.regs.get .rsp = s.regs.get .rsp ∧
    t.regs.get .r13 = s.regs.get .r13 ∧ (index t).toNat = i+1 :=
  back_state l h.pc h.row h.count lt h.live h.canonicalPC

theorem Back.frame (h : Back l p base i n adx a s) (r : Region)
    (valid : (⟨addr s,8⟩ : Region).Valid)
    (away : (⟨addr s,8⟩ : Region).Disjoint r) :
    let t := execute (back l) s
    LinkedReplay (Block.family (Calls.bytes adx p) base) a s (eventsFor (back l) s) (execute (back l) s) ∧
    ∀ q, r.Contains q → (Crypto.X86_64.byteView t.mem).cells q = (Crypto.X86_64.byteView s.mem).cells q := by
  refine ⟨h.run,?_⟩
  intro q hit
  rw [advance l s h.live h.canonicalPC,increased s h.live]
  change (Crypto.X86_64.byteView (s.mem.writeSize .q (addr s) (index s + 1))).cells q = _
  rw [Crypto.X86_64.byteView_write64]
  exact BlsPairingCheck.outside_store _ _ valid q (fun bad => away q ⟨bad,hit⟩)

#print axioms Back.frame
#print axioms Back.run
#print axioms Back.pair
#print axioms Back.state
end
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Loops
