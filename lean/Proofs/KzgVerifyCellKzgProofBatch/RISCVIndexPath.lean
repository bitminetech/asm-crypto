import Proofs.KzgVerifyCellKzgProofBatch.RISCVIndexReturn

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Blocks

open Crypto.Baseline (Region)
open Crypto.Kzg.BatchImages
open IndexCheck (Request)
open IndexCheck.RISCV64 (test resume target gate gate_log)
open Crypto.KzgCellIndices.RISCV64
open Crypto.Poly1305.RISCV64 (Replay loaded CodeGrants observations execute)
open Crypto.RISCV64 (CPU Access)

def inspected (s : CPU) (v : Input) := scanned v (invoked s v)
def tested (s : CPU) (v : Input) := resumed v (invoked s v)

/-- Code and data permissions at the index call and its continuation. -/
structure ScanAccess (c : Context) (l : Layout) (v : Input) (s : CPU) : Prop where
  valid : (⟨target (.cell v) s.pc,32⟩ : Region).Valid
  align : (stack s).body.toNat % 16 = 0
  code : loaded instructions (target (.cell v) s.pc) (beforeCall s)
  fetch : CodeGrants instructions (target (.cell v) s.pc) (beforeCall s)
  even : (resume (.cell v) s.pc).toNat % 2 = 0
  read : ∀ a, l.indices.area.Contains a → (beforeCall s).mem.canRead a 1 = true
  branch : Allowed c .checkResult (inspected s v)

variable {c : Context} {l : Layout} {v : Input} {s t : CPU}

theorem Dispatch.checker (d : Dispatch c l v s) (h : ScanAccess c l v s) :
    Checker l v s (beforeCall s) :=
  d.prepared.checker d.entry h.valid h.align h.code h.fetch h.even h.read

def scanEvents (l : Layout) (v : Input) (s : CPU) :=
  IndexCheck.RISCV64.trace l.indices (.cell v) s.pc

def testEvents (v : Input) (s : CPU) := observations (test (.cell v)) s

def ScanReplay (_c : Context) (v : Input) (s : CPU) (es : List (List Access)) :=
  Replay instructions (target (.cell v) s.pc) (invoked s v)
    (invocationOps (invoked s v)) es (inspected s v)

structure Checked (c : Context) (l : Layout) (v : Input) (s : CPU) (es fs : List (List Access)) : Prop where
  replay : ScanReplay c v s es
  memory : (inspected s v).mem = (invoked s v).mem
  branch : Path c (inspected s v) fs (tested s v)
  installed : Installed c (tested s v)
  position : (inspected s v).pc = resume (.cell v) s.pc
  status : (Request.cell v).Result ((inspected s v).reg 10)
  prior : Retained l v s (inspected s v)
  kept : Retained l v s (tested s v)
  route : Branch v s (tested s v)

attribute [local irreducible] beforeCall

theorem Dispatch.checked (d : Dispatch c l v s) (h : ScanAccess c l v s) :
    Checked c l v s (scanEvents l v s) (testEvents v (inspected s v)) := by
  have check := d.checker h
  obtain ⟨pos,rc,kept⟩ := afterScan d.prepared d.entry check
  obtain ⟨route,after⟩ := afterBranch kept pos rc
  have mem : (inspected s v).mem = (invoked s v).mem := check.native.2.1
  have image := sameImage (keep d.run d.loaded.image) mem
  have pc : (inspected s v).pc = c.base + BitVec.ofNat 64 (offset .checkResult) := by
    rw [← d.loaded.pc]
    exact pos
  have path : Path c (inspected s v) (testEvents v (inspected s v)) (tested s v) :=
    step .checkResult pc image h.branch
  exact ⟨check.native.1,mem,path,keep path image,pos,rc,kept,after,route⟩

#print axioms Dispatch.checked
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Blocks
