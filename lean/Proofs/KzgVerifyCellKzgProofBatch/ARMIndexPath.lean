import Proofs.KzgVerifyCellKzgProofBatch.ARMIndexReturn

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks

open Crypto.Baseline (Region)
open Crypto.Kzg.BatchImages
open IndexCheck (Request)
open IndexCheck.ARM64 (test resume target gate gate_log)
open Crypto.KzgCellIndices.ARM64
open Crypto.Poly1305.ARM64 (Replay)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem decodedEvents)

def inspected (s : State) (v : Input) := scanned v (invoked s v)
def tested (s : State) (v : Input) := resumed v (invoked s v)

/-- Code and data permissions at the index call and its continuation. -/
structure ScanAccess (c : Context) (l : Layout) (v : Input) (s : State) : Prop where
  valid : (⟨target (.cell v) s.pc,44⟩ : Region).Valid
  align : (stack s).body.toNat % 16 = 0
  code : (Crypto.KzgCellIndices.ARM64.image (target (.cell v) s.pc)).CodeLoaded (frameMem s 96)

variable {c : Context} {l : Layout} {v : Input} {s t : State}

theorem Dispatch.checker (d : Dispatch c l v s) (h : ScanAccess c l v s) :
    Checker l v s (beforeCall s) :=
  d.prepared.checker d.entry h.valid h.align d.loaded.live h.code

def scanEvents (l : Layout) (v : Input) (s : State) :=
  IndexCheck.ARM64.trace l.indices (.cell v) s.pc (stack s).body

def testEvents (v : Input) (s : State) := decodedEvents (test (.cell v)) s

def ScanReplay (_c : Context) (v : Input) (s : State) (es : List InstructionObservation) :=
  Replay (Crypto.KzgCellIndices.ARM64.image (target (.cell v) s.pc)) (invoked s v)
    (pointerCode v.indices) es (inspected s v)

structure Checked (c : Context) (l : Layout) (v : Input) (s : State) (es fs : List InstructionObservation) : Prop where
  replay : ScanReplay c v s es
  memory : (inspected s v).mem = (invoked s v).mem
  branch : Path c (inspected s v) fs (tested s v)
  installed : Installed c (tested s v)
  position : (inspected s v).pc = resume (.cell v) s.pc
  status : (Request.cell v).Result ((inspected s v).readReg64 .x0)
  prior : Retained l v s (inspected s v)
  kept : Retained l v s (tested s v)
  route : Branch v s (tested s v)

attribute [local irreducible] beforeCall

theorem Dispatch.checked (d : Dispatch c l v s) (h : ScanAccess c l v s) :
    Checked c l v s (scanEvents l v s) (testEvents v (inspected s v)) := by
  have check := d.checker h
  obtain ⟨pos,rc,kept⟩ := afterScan d.prepared d.entry d.loaded.live check
  obtain ⟨route,after⟩ := afterBranch kept pos rc
  have mem : (inspected s v).mem = (invoked s v).mem := check.native.2.1
  have image := sameImage (keep d.run d.loaded.image) mem
  have pc : (inspected s v).pc = c.base + BitVec.ofNat 64 (offset .checkResult) := by
    rw [← d.loaded.pc]
    exact pos
  have path : Path c (inspected s v) (testEvents v (inspected s v)) (tested s v) :=
    step .checkResult pc image after.live
  exact ⟨check.native.1,mem,path,keep path image,pos,rc,kept,after,route⟩

#print axioms Dispatch.checked
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks
