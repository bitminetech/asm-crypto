import Proofs.KzgVerifyCellKzgProofBatch.X86CellLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Cells
open Entrance.Blocks (Context Installed)
open Entrance.Rows
open Entrance (stack)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked)
open Parse (child target Start ParserGrant)
open Crypto.Kzg.BlobToPoly.X86_64 (CellVerifierSite SerialResult)
open Crypto.X86_64 (Event)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu} {p : Prefix}
  {ys : List CosetEvals} {y : CosetEvals}

structure Completed (c : Context) (l : Layout) (v : Input) (t : Cpu) (p : Prefix)
    (ys : List CosetEvals) (s : Cpu) : Prop where
  state : RowState l v t p ys.length s
  data : Checked l v p ys (byteView s.mem)
  count : ys.length = v.commitments.size
  parsed : v.cells.mapM cellToCosetEvals = .ok ys.toArray
  pc : s.rip = c.base + BitVec.ofNat 64 (site .cells).stop
  image : Installed c s
  live : s.ms = none

structure Invalid (c : Context) (v : Input) (t s : Cpu) : Prop where
  ref : reference v = (10,none)
  code : s.regs.get .rax = 10
  pc : s.rip = c.base + BitVec.ofNat 64 (Entrance.Blocks.offset .restore)
  sp : s.regs.get .rsp = (stack t).body
  image : Installed c s
  live : s.ms = none

variable {first : Cpu} {j : Log} {r : Trace}

theorem success (h : Run c l v t p first j (some ys) s) :
    Completed c l v t p ys s ∧ Entrance.Arrays.Keep first s := by
  cases h with
  | @complete rs ys s log u prev done exit =>
    obtain ⟨path,rfl⟩ := exit
    have here : Here c l v t p ys s := prev.here
    obtain ⟨count,parsed,pc⟩ := here.done (Nat.not_lt.mpr done.ge)
    have after := here.cursor.frame.1
    exact ⟨⟨here.test.1,here.test.2,count,parsed,pc,
      path.keeps_code c.text here.cursor.image,
      after.2.2.2.2.2.2.2.trans here.cursor.live⟩,(keep prev).trans after⟩

theorem Step.error (h : Step c l v t p ys s r none u) : Invalid c v t u := by
  cases h with
  | @bad _ _ _ _ z visit fail run err =>
    obtain ⟨stable,mem,status⟩ := gate_frame .cells z
    exact ⟨err,status.trans fail.result,fail.position,stable.1.trans visit.state.bind.sp,
      Entrance.Blocks.sameImage fail.image mem,stable.2.2.2.2.2.2.2.trans fail.live⟩

theorem failure (h : Run c l v t p first j none s) : Invalid c v t s := by
  cases h with
  | error _ last => exact Step.error last

theorem Completed.restart (h : Completed c l v t p ys s)
    (target : canonical (c.base + 640#64) = true)
    (rights : Entrance.Native.Rights c.auth s reset) :
    Counter.At c (.restart true) s :=
  ⟨h.pc,h.image,h.live,target,rights⟩

#print axioms success
#print axioms failure
#print axioms Completed.restart
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Cells
