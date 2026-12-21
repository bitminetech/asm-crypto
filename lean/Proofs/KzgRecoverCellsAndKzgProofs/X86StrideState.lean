import Proofs.KzgRecoverCellsAndKzgProofs.X86StrideOps

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Stride
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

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
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : Cpu} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Short (full sparse target)
open Arena (VectorAt)

def move (b : Block) (s : Cpu) := execute (code b) s
def events (b : Block) (s : Cpu) := rangeEvents (code b) s

def index (s : Cpu) := s.regs.get .rcx
def bound (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 8#64)

structure Access (c : Context) (b : Block) (s : Cpu) : Prop where
  image : Installed c s
  grants : Grants c b s

theorem Access.path {b : Block} (h : Access c b s)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset b)) : Path c s (events b s) (move b s) :=
  replay b s pc h.image h.grants

theorem length (b : Block) (s : Cpu) : (events b s).length ≤ 6 := by
  cases b <;> exact of_decide_eq_true rfl

structure Keep (s t : Cpu) : Prop extends Same s t where

theorem fixed (h : FactorCall.Keep s t) : Keep s t := by
  have k := Factors.fixed h
  exact ⟨⟨k.regs,k.live⟩⟩

theorem Filled.move (h : Filled l v u ys i s) (k : Keep s t) (m : t.mem = s.mem) :
    Filled l v u ys i t := by
  have f : Impact l v (stack u) .coefficients (byteView s.mem) (byteView t.mem) := by
    rw [m]
    exact ⟨fun _ _ _ _ => rfl⟩
  exact ⟨h.toFrame.update k.toSame f,by rw [m];exact h.values⟩

#print axioms Access.path
#print axioms length
#print axioms fixed
#print axioms Filled.move
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Stride
