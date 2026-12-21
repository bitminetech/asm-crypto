import Proofs.KzgRecoverCellsAndKzgProofs.X86Launch

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks

open Crypto.Baseline (Region)
open Crypto.Kzg.BatchImages
open IndexCheck (Request)
open IndexCheck.X86_64 (test resume target gate gate_log stackReads)
open Crypto.KzgCellIndices.X86_64
open Crypto.Poly1305.X86_64 (Replay loaded)
open X86
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

def inspected (s : Cpu) (v : Input) := scanned v (invoked s v)
def tested (s : Cpu) (v : Input) := resumed v (invoked s v)

/-- Code and data permissions at the index call and its continuation. -/
structure ScanAccess (c : Context) (l : Layout) (v : Input) (s : Cpu) : Prop where
  valid : (⟨target (.recover v) s.rip,39⟩ : Region).Valid
  align : (stack s).child.toNat % 16 = 8
  code : loaded instructions (target (.recover v) s.rip) (invoked s v)
  fetch : ∀ j < Crypto.Keccak256.byteLength instructions,
    canonical (target (.recover v) s.rip + BitVec.ofNat 64 j) = true ∧
    c.auth.executable (target (.recover v) s.rip + BitVec.ofNat 64 j)
  link : canonical (resume (.recover v) s.rip) = true
  range : (stackReads (.recover v) (stack s).child).Valid
  frame : ∀ a, (stackReads (.recover v) (stack s).child).Contains a →
    canonical a = true ∧ c.auth.readable a
  read : ∀ a, l.indices.area.Contains a → canonical a = true ∧ c.auth.readable a
  branch : Allowed c .checkResult (inspected s v)

variable {c : Context} {l : Layout} {v : Input} {s t : Cpu}

def Launch.checker (d : Launch c l v s) (h : ScanAccess c l v s) :
    Checker l v s (beforeCall s) :=
  d.prepared.checker d.entry h.valid h.align c.auth h.code h.fetch h.link h.range h.frame h.read

def scanEvents (l : Layout) (v : Input) (s : Cpu) :=
  IndexCheck.X86_64.trace l.indices (.recover v) s.rip (stack s).child

def testEvents (v : Input) (s : Cpu) := rangeEvents (test (.recover v)) s

def ScanReplay (c : Context) (v : Input) (s : Cpu) (es : List Event) :=
  Replay instructions (target (.recover v) s.rip) c.auth (invoked s v)
    (pointerCode v.indices) es (inspected s v)

structure Checked (c : Context) (l : Layout) (v : Input) (s : Cpu) (es fs : List Event) : Prop where
  replay : ScanReplay c v s es
  memory : (inspected s v).mem = (invoked s v).mem
  branch : Path c (inspected s v) fs (tested s v)
  installed : Installed c (tested s v)
  position : (inspected s v).rip = resume (.recover v) s.rip
  status : (Request.recover v).Result ((inspected s v).regs.get .rax)
  prior : Retained l v s (inspected s v)
  kept : Retained l v s (tested s v)
  route : Branch v s (tested s v)

attribute [local irreducible] beforeCall

theorem Launch.checked (d : Launch c l v s) (h : ScanAccess c l v s) :
    Checked c l v s (scanEvents l v s) (testEvents v (inspected s v)) := by
  let check := d.checker h
  obtain ⟨pos,rc,kept⟩ := afterScan d.prepared d.entry check
  obtain ⟨route,after⟩ := afterBranch kept pos rc (by rw [d.loaded.pc]; exact d.target)
  have mem : (inspected s v).mem = (invoked s v).mem := check.native.2.1
  have image := sameImage (keep d.run d.loaded.image) mem
  have pc : (inspected s v).rip = c.base + BitVec.ofNat 64 (offset .checkResult) := by
    rw [← d.loaded.pc]
    exact pos
  have path : Path c (inspected s v) (testEvents v (inspected s v)) (tested s v) :=
    step .checkResult pc image h.branch
  exact ⟨check.native.1,mem,path,keep path image,pos,rc,kept,after,route⟩

#print axioms Launch.checked
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Blocks
