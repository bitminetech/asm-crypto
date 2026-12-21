import Proofs.KzgVerifyCellKzgProofBatch.ARMPowerVisit

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell shifted previous field)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open EthLib.Cryptography.Bls (Fr)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : State}

def launch (c : Context) (s : State) := Calls.entered call c.base (args (tested s))

def trace (c : Context) (s : State) :=
  decodedEvents (code .test) s ++ decodedEvents (code .args) (tested s) ++
    Calls.callLog call c.base (args (tested s)).sp

attribute [local irreducible] args tested

theorem Visit.path (h : Visit c l v k p x i s) : Path c s (trace c s) (launch c s) := by
  have first := h.cursor.path
  have placed := Blocks.sameImage h.cursor.image h.cursor.effect.2.1
  have after := Blocks.sameImage h.cursor.image h.ready.2.1
  have live := h.ready.1.2.2.2.2.2.2.2.2.2.trans h.cursor.live
  have setup : Path c (tested s) (decodedEvents (code .args) (tested s)) (args (tested s)) := by
    unfold args
    exact replay (c := c) .args _ h.pc placed (by unfold args at live;exact live)
  have pre := first.append setup
  have step := Calls.call_replay (base := c.base) (args (tested s)) member h.ready.2.2.1 after live
  exact pre.append step

theorem Visit.paired (h : Visit c l v k p x i s) (g : Visit c l v k p x i t) :
    ∃ log, Path c s log (launch c s) ∧ Path c t log (launch c t) ∧ log.length = 7 := by
  have pc := h.cursor.pc.trans g.cursor.pc.symm
  have sp := h.cursor.bank.sp.trans g.cursor.bank.sp.symm
  have idx := BitVec.eq_of_toNat_eq (h.cursor.idx.trans g.cursor.idx.symm)
  have count := BitVec.eq_of_toNat_eq (h.cursor.bank.count.trans g.cursor.bank.count.symm)
  have eq := (Control.same_trace s t pc sp idx count).1
  have setup := args_trace _ _ (h.pc.trans g.pc.symm) (h.bank.sp.trans g.bank.sp.symm)
  have same : trace c s = trace c t := by
    rw [trace,trace,eq,setup,h.ready.1.1,g.ready.1.1,sp]
  exact ⟨_,h.path,same.symm ▸ g.path,rfl⟩

theorem Visit.fields (h : Visit c l v k p x i s) :
    (launch c s).readReg64 .x0 = (cell l v i).base ∧
    (launch c s).readReg64 .x1 = (Transcript.field l v).base ∧
    (launch c s).readReg64 .x2 = (cell l v (i+1)).base ∧
    (launch c s).sp = k.body ∧
    (launch c s).readReg64 .lr = CellRoutine.link 4 call c.base := by
  obtain ⟨keep,_,_,a,b,d⟩ := h.ready
  exact ⟨a,b,d,keep.1.trans h.cursor.bank.sp,rfl⟩

#print axioms Visit.path
#print axioms Visit.paired
#print axioms Visit.fields
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Powers
