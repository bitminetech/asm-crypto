import Proofs.KzgVerifyImpl.RISCVAddPResult
import Proofs.KzgVerifyBlobKzgProofBatch.Addition
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVGeneratorPair

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointAdd
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Addition (Inputs left right result)
open Crypto.BlsG1Double (pointRegion readPoint pointValue)


def call (p : Bool) : Dispatch.Call := (if p then 1128 else 964,"crypto_bls_g1_add",-32432)
def target (ctx : Context) (p : Bool) := Dispatch.target ctx.profile (call p) ctx.base
def link (ctx : Context) (p : Bool) := Dispatch.link 4 (call p) ctx.base

structure Effect (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s t : CPU) : Prop where
  pc : t.pc = link ctx p
  sp : t.reg 2 = s.reg 2
  frame : ∀ q, r.Contains q → ¬(result r n i p).Contains q → t.mem.cells q = s.mem.cells q
  value : pointValue t.mem (result r n i p).base =
    BlsG1Add.reference (readPoint s.mem (left r n i p).base) (readPoint s.mem (right r p).base)
  outside : ∀ q, ¬(Crypto.HMACSHA256.stackRegion (s.reg 2) 1504).Contains q →
    ¬(result r n i p).Contains q → t.mem.cells q = s.mem.cells q
  saved : t.reg 9 = s.reg 9 ∧
    t.reg 18 = s.reg 18 ∧
    t.reg 19 = s.reg 19 ∧
    t.reg 20 = s.reg 20 ∧
    t.reg 21 = s.reg 21 ∧
    t.reg 22 = s.reg 22 ∧
    t.reg 23 = s.reg 23 ∧
    t.reg 25 = s.reg 25 ∧
    t.reg 26 = s.reg 26 ∧
    t.reg 27 = s.reg 27 ∧
    t.reg 8 = s.reg 8 ∧
    t.reg 24 = s.reg 24

variable {ctx : Context} {r : Region} {i n cap : Nat} {p : Bool} {s t : CPU}
    {u v : Point}


open Crypto.Kzg.VerifyImpl.RISCV64.Stages (AddPSite)

structure Site (ctx : Context) (r : Region) (n i : Nat) (p : Bool) (s : CPU) : Prop where
  pc : s.pc = target ctx p
  ret : s.reg 1#5 = link ctx p
  src : (Crypto.BlsG1Add.Standard.RISCV64.layout s).first = (left r n i p).base
  arg : (Crypto.BlsG1Add.Standard.RISCV64.layout s).second = (right r p).base
  dst : (Crypto.BlsG1Add.Standard.RISCV64.layout s).destination = (result r n i p).base
  access : AddPSite s
  extent : (Crypto.BlsG1Add.Standard.RISCV64.stackRegion s).Valid
  away : (Crypto.BlsG1Add.Standard.RISCV64.stackRegion s).Disjoint r


def Site.child (h : Site ctx r n i p s) (ready : Ready r cap n)
    (points : Inputs r n i p s.mem u v) :
    Crypto.BlsG1Add.Standard.RISCV64.Ambient.Call (target ctx p) := by
  have facts := points.space (d := Crypto.BlsG1Add.Standard.RISCV64.layout s) ready h.away h.src h.arg h.dst
  have g := h.access
  exact {
    cpu := s
    pc := h.pc
    placed := g.placed
    sourceValid := facts.sourceValid
    outputValid := by rw [h.dst];exact facts.out.valid
    stackValid := h.extent
    poolValid := g.poolValid
    oneValid := g.oneValid
    codeValid := g.codeValid
    stackSource := facts.stackSource
    stackOutput := by rw [h.dst];exact fun q hit => h.away q ⟨hit.1,facts.out.inside q hit.2⟩
    stackPool := g.stackPool
    stackOne := g.stackOne
    stackCode := g.stackCode
    outPool := g.outPool
    outOne := g.outOne
    outCode := g.outCode
    disjoint := facts.disjoint
    readSource := g.readSource
    readStack := g.readStack
    readPool := g.readPool
    readOne := g.readOne
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    stackAligned := g.stackAligned
    returnAligned := g.returnAligned
    sourceAligned := facts.aligned
    outputAligned := by rw [h.dst];exact facts.out.aligned
    canonical := facts.canonical
    oneMatches := g.oneMatches
    modulusMatches := g.modulusMatches
    inverseMatches := g.inverseMatches
    curveFirst := facts.curves.1
    curveSecond := facts.curves.2 }

#print axioms Site.child

end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PointAdd
