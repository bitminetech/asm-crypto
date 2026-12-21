import Proofs.KzgVerifyCellKzgProofBatch.X86SumCopy

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : Cpu}

attribute [local irreducible] args located launch result

open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.Kzg.BatchImages.X86_64 (record rd)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.Kzg.CellChallenge.X86_64 (observes)

def restore (s : Cpu) := execute (code .restore) s

theorem restore_effect (s : Cpu) (live : s.ms = none) :
    let t := restore s
    Arrays.Keep s t ∧ t.mem = s.mem ∧ t.rip = s.rip + 5#64 ∧
    t.regs.get .rdi = s.mem.readSize .q (s.regs.get .rsp + 120#64) := by
  simp only [restore,execute,code,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live]
  simp (config := {decide := true}) [Arrays.Keep,Regs.get_set_ne]

theorem restore_trace (s t : Cpu) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    Native.eventsFor (code .restore) s = Native.eventsFor (code .restore) t := by
  simp (config := {decide := true}) [code,Native.eventsFor,Native.data,observes,localAccesses,
    operandAccess,dataAccesses,loadWord,fromReg,Ea.addr,Ea.offset,Size.bytes,pc,sp]

def restored (c : Context) (s : Cpu) := restore (result c s)
def copied (c : Context) (s : Cpu) := VectorCopy.copied (restored c s)

theorem Site.restored (h : Site c l v p y u i s) :
    let t := Sum.restored c s
    Arrays.Keep (result c s) t ∧ t.mem = (result c s).mem ∧ t.rip = c.base + 1085#64 ∧
    t.regs.get .rdi = (Totals.cell l v h.visit.index).base ∧
    t.regs.get .rsp = (stack u).body ∧ t.ms = none := by
  obtain ⟨k,m,pc,d⟩ := restore_effect _ h.effect.1.live
  refine ⟨k,m,?_,d.trans h.pointer,k.1.trans h.returned.2,k.2.2.2.2.2.2.2.trans h.effect.1.live⟩
  rw [Sum.restored,pc,h.returned.1,BitVec.add_assoc];rfl

theorem Site.restore_path (h : Site c l v p y u i s) (image : Installed c (result c s))
    (grant : Grants c .restore (result c s)) :
    Path c (result c s) (Native.eventsFor (code .restore) (result c s)) (Sum.restored c s) :=
  replay (c := c) .restore _ h.returned.1 image grant

theorem Site.copy_path (h : Site c l v p y u i s) (image : Installed c (result c s))
    (grant : VectorCopy.Ready c (Sum.restored c s) VectorCopy.moves) :
    VectorCopy.Walk c (Sum.restored c s) (VectorCopy.trace VectorCopy.moves (Sum.restored c s))
      (copied c s) ∧ Installed c (copied c s) := by
  obtain ⟨_,mem,pc,_,_,live⟩ := h.restored
  have step := VectorCopy.replay (off := 1085) (VectorCopy.linked c.adx) pc
    (Blocks.sameImage image mem) grant
  rw [copied,← VectorCopy.effect _ live]
  exact step

#print axioms restore_effect
#print axioms restore_trace
#print axioms Site.restored
#print axioms Site.restore_path
#print axioms Site.copy_path
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Sum
