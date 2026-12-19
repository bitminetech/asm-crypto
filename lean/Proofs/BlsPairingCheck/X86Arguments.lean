import Proofs.BlsPairingCheck.X86Ports
import Proofs.BlsPairingCheck.X86Code
import Proofs.BlsMillerLoop.X86Carry

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop.X86_64 (Prepared Carried)

structure Pointers (l : Layout) (i n k : Nat) (s : X86.Cpu) : Prop where
  work : s.regs.get .rbp = l.work
  output : s.regs.get .r12 = l.valid
  remaining : s.regs.get .r13 = BitVec.ofNat 64 n
  current : s.regs.get .r14 = l.current i
  count : s.regs.get .r15 = BitVec.ofNat 64 k

variable {s t : X86.Cpu} {l : Layout} {i n k : Nat} {len : Word}

theorem Pointers.carry (h : Pointers l i n k s) (r : Carried s t) :
    Pointers l i n k t :=
  ⟨r.rbp.trans h.work,
   r.r12.trans h.output,
   r.r13.trans h.remaining,
   r.r14.trans h.current,
   r.r15.trans h.count⟩

private theorem move_effect (s : Cpu) (d a : GPR) (live : s.ms = none) :
    X86.step (move d a) s = {s with regs := s.regs.set d (s.regs.get a), rip := s.rip + 3#64} :=
  Crypto.BlsFp2Neg.X86_64.move_effect s d a live


theorem prepare_g1 (current : s.regs.get .r14 = l.current i) (slot : s.regs.get .rbx = l.row k) (live : s.ms = none) :
    let t := execute g1Args s
    BlsMillerLoop.X86_64.Prepared s t 10#64 ∧ G1Args l i k t := by
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [g1Args,execute,Crypto.BlsFp2Neg.X86_64.lea_reg,live,
    Regs.get_set_ne,← current,← slot,BitVec.add_assoc]

theorem prepare_conj (work : s.regs.get .rbp = l.work) (live : s.ms = none) :
    let t := execute conjArgs s
    BlsMillerLoop.X86_64.Prepared s t 14#64 ∧ ConjArgs l t := by
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [conjArgs,execute,Crypto.BlsFp2Neg.X86_64.lea_reg,live,
    Regs.get_set_ne,Layout.temp,Layout.queue,← work,BitVec.add_assoc]

theorem prepare_miller (work : s.regs.get .rbp = l.work) (count : s.regs.get .r15 = BitVec.ofNat 64 k) (live : s.ms = none) :
    let t := execute millerArgs s
    BlsMillerLoop.X86_64.Prepared s t 24#64 ∧ MillerArgs l k t := by
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [millerArgs,conjArgs,move_effect,execute,Crypto.BlsFp2Neg.X86_64.lea_reg,live,
    Regs.get_set_ne,Layout.temp,Layout.queue,← work,Layout.pool,← count,BitVec.add_assoc]

theorem prepare_mul (work : s.regs.get .rbp = l.work) (live : s.ms = none) :
    let t := execute mulArgs s
    BlsMillerLoop.X86_64.Prepared s t 18#64 ∧ MulArgs l t := by
  dsimp only
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [mulArgs,execute,Crypto.BlsFp2Neg.X86_64.lea_reg,live,
    Regs.get_set_ne,Layout.temp,Layout.queue,← work,BitVec.add_assoc]

#print axioms Pointers.carry
#print axioms prepare_g1
#print axioms prepare_conj
#print axioms prepare_miller
#print axioms prepare_mul

end Crypto.BlsPairingCheck.X86_64
