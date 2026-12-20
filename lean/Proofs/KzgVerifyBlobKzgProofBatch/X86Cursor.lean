import Proofs.KzgVerifyBlobKzgProofBatch.X86CopyEntry
import Proofs.KzgVerifyBlobKzgProofBatch.X86LoopPair
import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptStep

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 30000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Cursor
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (Address Region Authority)
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_write64 dataAccesses operandAccess)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.Kzg.CellChallenge.X86_64 (Ready eventsFor observes)
open Loops (Back back addr)

def inc : Instr := ⟨.bin .add .q (.mem (fromReg .rsp 88)) (.imm 160),9⟩
def atStack (s : Cpu) := s.regs.get .rsp + 88#64
def cursor (s : Cpu) := s.mem.readSize .q (atStack s)
def updated (s : Cpu) := step inc s
def next (s : Cpu) := execute (back .transcript) (updated s)
def log (s : Cpu) := eventsFor [inc] s ++ eventsFor (back .transcript) (updated s)

theorem linked (adx : Bool) {p : Placement} (h : p ∈ Calls.profiles adx) :
    Block.checkSequence (Calls.bytes adx p) 652 [inc] = true := by
  have all : (Calls.profiles adx).all (fun q => Block.checkSequence (Calls.bytes adx q) 652 [inc]) = true :=
    by cases adx <;> decide +kernel
  exact List.all_eq_true.mp all p h

theorem effect (s : Cpu) (live : s.ms = none) :
    updated s = {s with mem := s.mem.writeSize .q (atStack s) (cursor s + 160)
                        flags := Flags.add .q (cursor s) 160 s.flags
                        rip := s.rip + 9#64} := by
  simp (config := {decide := true}) [updated,inc,atStack,cursor,step,Cpu.stopped,live,Cpu.readOperand,
    Cpu.writeOperand,Cpu.readMem,Cpu.writeMem,fromReg,Ea.addr,Ea.offset,Value.trunc_q,Cpu.setFlags,
    Cpu.setRip,Flags.addResult,BitVec.add_comm]

structure Exit (p : Placement) (base : Address) (r : Region) (n i : Nat)
    (adx : Bool) (a : Authority) (s : Cpu) : Prop where
  profile : p ∈ Calls.profiles adx
  pc : s.rip = base + 652#64
  code : loaded (Calls.bytes adx p) base s
  text : CodeAuthority (Calls.bytes adx p) base a
  live : s.ms = none
  ready : Ready a s [inc]
  valid : (⟨atStack s,8⟩ : Region).Valid
  away : (⟨atStack s,8⟩ : Region).Disjoint r
  validIdx : (⟨addr (updated s),8⟩ : Region).Valid
  awayIdx : (⟨addr (updated s),8⟩ : Region).Disjoint r
  ptr : cursor s = (Transcript.record r n i).base
  jump : Back .transcript p base i n adx a (updated s)

variable {p : Placement} {base : Address} {r : Region} {n i : Nat} {s t : Cpu} {adx : Bool} {a b : Authority}

theorem Exit.trace (h : Exit p base r n i adx a s) (g : Exit p base r n i adx b t)
    (sp : s.regs.get .rsp = t.regs.get .rsp) : log s = log t := by
  have pc := h.pc.trans g.pc.symm
  have stack : (updated s).regs.get .rsp = (updated t).regs.get .rsp := by
    rw [effect s h.live,effect t g.live];exact sp
  have last := (Loops.same_trace .transcript (updated s) (updated t) h.jump.live g.jump.live
    (h.jump.pc.trans g.jump.pc.symm) stack).2
  have eq (u : Cpu) : eventsFor (back .transcript) u =
      Crypto.HMACSHA256.X86_64.rangeEvents (back .transcript) u := by rfl
  rw [log,log,eq,eq,last]
  simp (config := {decide := true}) [eventsFor,inc,observes,localAccesses,dataAccesses,operandAccess,
    Ea.addr,Ea.offset,fromReg,Size.bytes,pc,sp]

theorem Exit.run (h : Exit p base r n i adx a s) :
    LinkedReplay (Block.family (Calls.bytes adx p) base) a s (log s) (next s) ∧
    (∀ q, r.Contains q → (byteView (next s).mem).cells q = (byteView s.mem).cells q) ∧
    cursor (updated s) = (Transcript.record r n (i+1)).base := by
  obtain ⟨_,front,_,eq⟩ := Block.replay_sequence (linked adx h.profile) h.pc h.text h.code h.ready
  rw [eq] at front
  obtain ⟨path,frame⟩ := h.jump.frame r h.validIdx h.awayIdx
  refine ⟨front.append path,fun q hit => (frame q hit).trans ?_,?_⟩
  · rw [effect s h.live]
    change (byteView (s.mem.writeSize .q (atStack s) (cursor s + 160))).cells q = _
    rw [byteView_write64]
    exact BlsPairingCheck.outside_store _ _ h.valid q (fun bad => h.away q ⟨bad,hit⟩)
  · rw [effect s h.live]
    change (s.mem.writeSize .q (atStack s) (cursor s + 160)).readSize .q (atStack s) = _
    rw [Crypto.X86_64.read64_write64,h.ptr]
    exact Transcript.cursor_next r n i

#print axioms linked
#print axioms effect
#print axioms Exit.trace
#print axioms Exit.run
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Cursor
