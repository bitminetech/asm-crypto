import Proofs.KzgRecoverCellsAndKzgProofs.ARMStrideOps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Stride
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : State} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Short (full sparse target)
open Arena (VectorAt)

def move (b : Block) (s : State) := runDecoded (code b) s
def events (b : Block) (s : State) := decodedEvents (code b) s

def index (s : State) := s.readReg64 .x9
def bound (s : State) := s.readReg64 .x26

structure Access (c : Context) (b : Block) (s : State) : Prop where
  image : Installed c s
  grants : Grants c b s

theorem Access.path {b : Block} (h : Access c b s)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b)) : Path c s (events b s) (move b s) :=
  replay b s pc h.image h.grants

theorem length (b : Block) (s : State) : (events b s).length ≤ 6 := by
  cases b <;> exact of_decide_eq_true rfl

structure Keep (s t : State) : Prop extends Same s t where
  dst : t.readReg64 .x27 = s.readReg64 .x27

theorem fixed (h : FactorCall.Keep s t) : Keep s t := by
  obtain ⟨a,b,_,_,d,e,f,_,i,j,k,m⟩ := h
  refine ⟨⟨?_,m,k,i⟩,j⟩
  simp only [Factors.main,bank,a,b,d,e,f]

theorem Filled.move (h : Filled l v u ys i s) (k : Keep s t) (m : t.mem = s.mem) :
    Filled l v u ys i t := by
  have f : Impact l v (stack u) .coefficients s.mem t.mem := by
    rw [m]
    exact ⟨fun _ _ _ _ => rfl⟩
  exact ⟨h.toFrame.update k.toSame f,by rw [m];exact h.values,k.dst.trans h.dst⟩

#print axioms Access.path
#print axioms length
#print axioms fixed
#print axioms Filled.move
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Stride
