import Proofs.KzgVerifyCellKzgProofBatch.X86JourneyABI

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput)
open Entrance.Rows (Counter Path)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.X86_64 (Event)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

open Entrance.Rows (tested)
open Crypto.Baseline (Address)

theorem Commitments.Visit.outside {test args body}
    (h : Commitments.Visit c l v t p s test args body u)
    (q : Address) (free : ¬(stack t).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    (byteView u.mem).cells q = (byteView s.mem).cells q := by
  have st := h.invoke.here.test.1
  have good := (h.invoke.here.enter h.invoke.lt h.invoke.args).1
  have impact := h.segment.impact h.invoke.start st.bind.sp
  have eq := impact.outside st.table.room.space.room q free (fun z => away (good.buffer.inside q z))
  rw [h.invoke.here.cursor.frame.2.1] at eq
  exact eq

theorem Proofs.Visit.outside {test args body}
    (h : Proofs.Visit c l v t p ys ps s test args body u)
    (q : Address) (free : ¬(stack t).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    (byteView u.mem).cells q = (byteView s.mem).cells q := by
  have st := h.invoke.here.test.1
  have good := h.invoke.valid
  have impact := h.segment.impact h.invoke.start st.bind.sp
  have eq := impact.outside st.table.room.space.room q free (fun z => away (good.buffer.inside q z))
  rw [h.invoke.here.cursor.frame.2.1] at eq
  exact eq

theorem Cells.Visit.outside {test args body}
    (h : Cells.Visit c l v t p ys s test args body u)
    (q : Address) (free : ¬(stack t).full.Contains q) (away : ¬(l.scratch v).Contains q) :
    (byteView u.mem).cells q = (byteView s.mem).cells q := by
  have st := h.invoke.here.test.1
  have good := h.invoke.valid
  have impact := h.invoke.start.impact st.table.room.ready h.invoke.lt h.invoke.site h.result
  have eq := impact.outside st.table.room.space.room q free (fun z => away (good.buffer.inside q z))
  rw [h.invoke.here.cursor.frame.2.1] at eq
  exact eq

#print axioms Commitments.Visit.outside
#print axioms Proofs.Visit.outside
#print axioms Cells.Visit.outside
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64
