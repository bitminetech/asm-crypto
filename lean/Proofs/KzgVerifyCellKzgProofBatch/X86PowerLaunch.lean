import Proofs.KzgVerifyCellKzgProofBatch.X86PowerVisit

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell shifted previous field)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open EthLib.Cryptography.Bls (Fr)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : Cpu}

def launch (c : Context) (s : Cpu) := Calls.entered call c.base (args (tested s))

def trace (_c : Context) (s : Cpu) :=
  Native.eventsFor (code .test) s ++ Native.eventsFor (code .args) (tested s) ++
    [((args (tested s)).rip,Calls.call call,Calls.callPush (args (tested s)))]

attribute [local irreducible] args tested

theorem Visit.path (h : Visit c l v k p x i s) : Path c s (trace c s) (launch c s) := by
  have first := h.cursor.path h.test
  have placed := Blocks.sameImage h.cursor.image (h.cursor.effect h.test).2.1
  have after := Blocks.sameImage h.cursor.image h.ready.2.1
  have live := h.ready.1.2.2.2.2.2.2.2.trans h.cursor.live
  have setup : Path c (tested s) (Native.eventsFor (code .args) (tested s)) (args (tested s)) := by
    unfold args
    exact replay (c := c) .args _ h.pc placed h.rights
  have pre := first.append setup
  have step := Placed.call_replay (base := c.base) (args (tested s)) (member c.adx)
    h.ready.2.2.1 after live h.target h.push
  exact pre.append (Native.lift step)

theorem Visit.paired (h : Visit c l v k p x i s) (g : Visit c l v k p x i t) :
    ∃ log, Path c s log (launch c s) ∧ Path c t log (launch c t) ∧ log.length = 9 := by
  have pc := h.cursor.pc.trans g.cursor.pc.symm
  have sp := h.cursor.bank.sp.trans g.cursor.bank.sp.symm
  have eq : Native.eventsFor (code .test) s = Native.eventsFor (code .test) t := by
    change Crypto.HMACSHA256.X86_64.rangeEvents (code .test) s = Crypto.HMACSHA256.X86_64.rangeEvents (code .test) t
    exact (Control.same_trace s t h.cursor.live g.cursor.live pc sp).1
  have setup := args_trace _ _ h.live g.live (h.pc.trans g.pc.symm) (h.bank.sp.trans g.bank.sp.symm)
  have same : trace c s = trace c t := by
    rw [trace,trace,eq,setup,h.ready.2.2.1,g.ready.2.2.1,Calls.callPush,Calls.callPush,h.ready.1.1,g.ready.1.1,sp]
  exact ⟨_,h.path,same.symm ▸ g.path,rfl⟩

theorem Visit.fields (h : Visit c l v k p x i s) :
    (launch c s).regs.get .rdi = (cell l v i).base ∧
    (launch c s).regs.get .rsi = (Transcript.field l v).base ∧
    (launch c s).regs.get .rdx = (cell l v (i+1)).base ∧
    (launch c s).regs.get .rsp = k.body - 8#64 ∧
    (launch c s).mem.readSize .q ((launch c s).regs.get .rsp) = CellRoutine.link 5 call c.base := by
  obtain ⟨keep,_,_,a,b,d⟩ := h.ready
  simp (config := {decide := true}) [launch,Calls.entered,Regs.get_set_ne,a,b,d,
    keep.1,h.cursor.bank.sp,Crypto.X86_64.read64_write64]

#print axioms Visit.path
#print axioms Visit.paired
#print axioms Visit.fields
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
