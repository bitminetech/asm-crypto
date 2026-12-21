import Proofs.KzgVerifyCellKzgProofBatch.X86Early
import Proofs.KzgVerifyCellKzgProofBatch.X86Finish

set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 64000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Epilogue

open Crypto.Kzg.BatchImages.X86_64 (startCode reportShort cellJump leave)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.Baseline (Address Authority)
open X86
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Block (family replay_sequence checkSequence)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)
open Crypto.ChaCha20.X86_64 (execute)
open Finish (status)

def mark (s : Cpu) := execute status s
def finish (s : Cpu) := execute (leave .cell) (mark s)
def events (s : Cpu) := rangeEvents status s ++ rangeEvents (leave .cell) (mark s)

variable {c : Context} {s t : Cpu}

theorem marked (pos : s.rip = c.base + 2322#64) (live : s.ms = none) :
    (mark s).rip = c.base + 2327#64 ∧ (mark s).regs.get .rsp = s.regs.get .rsp ∧
    (mark s).mem = s.mem ∧ (mark s).ms = none := by
  simp only [mark,status,execute,List.foldl_cons,List.foldl_nil]
  rw [step_mov_reg_imm .d .rax _ (show Live s from live)]
  exact ⟨by change s.rip + 5#64 = _;rw [pos];bv_omega,rfl,rfl,live⟩

structure Ready (c : Context) (s : Cpu) : Prop where
  image : Installed c s
  pos : s.rip = c.base + 2322#64
  live : s.ms = none
  head : Crypto.Kzg.CellChallenge.X86_64.Ready c.auth s status
  tail : Blocks.Allowed c .restore (mark s)

theorem Ready.path (d : Ready c s) : Path c s (events s) (finish s) := by
  have m := marked d.pos d.live
  have check : checkSequence (Calls.bytes c.adx .verify) 2322 status = true := by
    cases c.adx <;> decide +kernel
  obtain ⟨_,head,_,log⟩ := replay_sequence (off := 2322) (ops := status)
    check d.pos c.text d.image d.head
  rw [log] at head
  have tail := d.tail
  have last := Blocks.step .restore (s := mark s) (c := c) m.1
    (Blocks.sameImage d.image m.2.2.1) tail
  exact head.append last

theorem length (s : Cpu) : (events s).length = 9 := by rfl

theorem Ready.trace (d : Ready c s) (e : Ready c t)
    (stk : s.regs.get .rsp = t.regs.get .rsp) : events s = events t := by
  obtain ⟨p,b,_,h⟩ := marked d.pos d.live
  obtain ⟨q,g,_,k⟩ := marked e.pos e.live
  have pc := d.pos.trans e.pos.symm
  have same := p.trans q.symm
  have post := b.trans (stk.trans g.symm)
  have eq : rangeEvents status s = rangeEvents status t := by
    simp only [status,rangeEvents,pc]
    rfl
  rw [events,events,eq]
  rw [ExitTrace.return_events _ h,ExitTrace.return_events _ k,same,post]

#print axioms Ready.trace
#print axioms marked
#print axioms Ready.path
#print axioms length
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Epilogue
