import Proofs.KzgVerifyImpl.ARMAddPResult
import Proofs.KzgVerifyBlobKzgProofBatch.Addition
import Proofs.KzgVerifyBlobKzgProofBatch.ARMGeneratorPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointAdd
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Addition (Inputs left right result)
open Crypto.BlsG1Double (pointRegion readPoint pointValue)


def call (p : Bool) : Dispatch.Call := (if p then 1244 else 1024,"crypto_bls_g1_add",-46112)
def target (ctx : Context) (p : Bool) := Dispatch.target ctx.profile (call p) ctx.base
def link (ctx : Context) (p : Bool) := Dispatch.link 4 (call p) ctx.base

structure Effect (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s t : State) : Prop where
  pc : t.pc = link ctx p
  sp : t.sp = s.sp
  frame : ∀ q, r.Contains q → ¬(result r n i p).Contains q → t.mem.cells q = s.mem.cells q
  value : pointValue t.mem (result r n i p).base =
    BlsG1Add.reference (readPoint s.mem (left r n i p).base) (readPoint s.mem (right r p).base)
  outside : ∀ q, ¬(Crypto.HMACSHA256.stackRegion (s.sp) 1424).Contains q →
    ¬(result r n i p).Contains q → t.mem.cells q = s.mem.cells q
  saved : t.readReg64 .x19 = s.readReg64 .x19 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.readReg64 .x25 = s.readReg64 .x25 ∧
    t.readReg64 .x26 = s.readReg64 .x26 ∧
    t.readReg64 .x28 = s.readReg64 .x28
  live : t.status = .Running

variable {ctx : Context} {r : Region} {i n cap : Nat} {p : Bool} {s t : State}
    {u v : Point}


open Crypto.Kzg.VerifyImpl.ARM64.Stages (AddPSite)

structure Site (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s : State) : Prop where
  pc : s.pc = target ctx p
  ret : s.readReg64 .lr = link ctx p
  src : (Crypto.BlsG1Add.ARM64.layout s).first = (left r n i p).base
  arg : (Crypto.BlsG1Add.ARM64.layout s).second = (right r p).base
  dst : (Crypto.BlsG1Add.ARM64.layout s).destination = (result r n i p).base
  access : AddPSite (target ctx p) s
  extent : (Crypto.BlsG1Add.Standard.ARM64.stackRegion s).Valid
  away : (Crypto.BlsG1Add.Standard.ARM64.stackRegion s).Disjoint r
  live : s.status = .Running

def Site.child (h : Site ctx r n i p s) (ready : Ready r cap n)
    (points : Inputs r n i p s.mem u v) :
    Crypto.BlsG1Add.Standard.ARM64.Ambient.Call (target ctx p) := by
  have facts := points.space (d := Crypto.BlsG1Add.ARM64.layout s) ready h.away h.src h.arg h.dst
  have g := h.access
  exact {
    cpu := s
    pc := h.pc
    live := h.live
    code := g.code
    codeValid := g.codeValid
    poolValid := g.poolValid
    oneValid := g.oneValid
    stackValid := h.extent
    sourceValid := facts.sourceValid
    outputValid := by rw [h.dst];exact facts.out.valid
    disjoint := facts.disjoint
    stackSource := facts.stackSource
    stackOutput := by rw [h.dst];exact fun q hit => h.away q ⟨hit.1,facts.out.inside q hit.2⟩
    stackPool := g.stackPool
    stackOne := g.stackOne
    stackCode := g.stackCode
    outPool := g.outPool
    outOne := g.outOne
    outCode := g.outCode
    readSource := g.readSource
    readPool := g.readPool
    readOne := g.readOne
    readStack := g.readStack
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    aligned := g.aligned
    alignedReturn := g.alignedReturn
    alignedSource := facts.aligned
    alignedOutput := by rw [h.dst];exact facts.out.aligned
    canonical := facts.canonical
    modulusMatches := g.modulusMatches
    oneMatches := g.oneMatches
    inverseMatches := g.inverseMatches
    alignedCode := g.alignedCode
    curveFirst := facts.curves.1
    curveSecond := facts.curves.2 }

#print axioms Site.child

end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PointAdd
