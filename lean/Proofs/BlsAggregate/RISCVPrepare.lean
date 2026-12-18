import Proofs.BlsAggregate.RISCVEntry
import Proofs.BlsAggregate.RISCVInit

set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsAggregate.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsG2Uncompress (infinityStores)
open Crypto.BlsG2Mul (Holds)
open EthLib.Cryptography.Bls (G1)

structure Registers (o : CPU) (i : Nat) (side : Bool) (s : CPU) : Prop where
  stack : s.reg 2#5 = (layoutAt o).low
  destination : s.reg 18#5 = (output o).base
  cursor : s.reg 19#5 = ((header o).slot i).base
  count : s.reg 20#5 = (header o).remaining i
  left : s.reg 21#5 = (layoutAt o).address side
  right : s.reg 22#5 = (layoutAt o).address (!side)

def starting (s : CPU) := execute [firstSignature] s
def prepared (s : CPU) := execute selectBuffers (initDone (starting s))

structure PreparedState (o s t : CPU) : Prop where
  regs : Registers o 0 false t
  pc : t.pc = o.pc + 186#64
  memory : t.mem = infinityStores s.mem (layoutAt o).low (oneLiteral o.pc).base

theorem init_grants (o : CPU)
    (v : Placement (layoutAt o) (header o) (output o) (oneLiteral o.pc)) :
    InitGrants o.pc (layoutAt o).low := by
  have x := v.window 0 48 (by decide)
  simp only [BitVec.add_zero] at x
  have y := v.window 96 48 (by decide)
  exact ⟨v.poolValid,x.1,y.1,x.2,y.2⟩

theorem prepare_effect (o s : CPU) (capt : Captured o s) (ne : (header o).count ≠ 0)
    (v : Placement (layoutAt o) (header o) (output o) (oneLiteral o.pc))
    : PreparedState o s (prepared s) := by
  have pc := capt.pc
  rw [if_neg ne] at pc
  have origin : s.reg 2#5 = (layoutAt o).low := capt.stack
  obtain ⟨k,n,o',p,m,r⟩ := first_effect s
  have pos : (starting s).pc = o.pc + 74#64 := by rw [starting,r,pc,BitVec.add_assoc];rfl
  have access := init_grants o v
  have mid : (starting s).reg 2#5 = (layoutAt o).low := p.trans origin
  rw [← mid] at access
  have init := init_effect o.pc (starting s) pos access
  obtain ⟨a,b,d,f,e,q,h,u⟩ := select_effect (initDone (starting s))
  have low := (init.saved 2#5 (.inl rfl)).trans mid
  have adr : (starting s).reg 19#5 = ((header o).slot 0).base := by
    change (starting s).reg 19#5 = s.reg 19#5 + s.reg 9#5 at k
    rw [k,capt.offset,capt.source,BitVec.add_comm]
    simp only [Header.slot,Header.region,Crypto.HMACSHA256.regionSlice,Nat.mul_zero,Nat.add_zero]
    rfl
  refine ⟨⟨q.trans low,e.trans ((init.saved 18#5 (.inr (.inl rfl))).trans (o'.trans capt.output)),
    d.trans ((init.saved 19#5 (.inr (.inr (.inl rfl)))).trans adr),
    f.trans ((init.saved 20#5 (.inr (.inr (.inr rfl)))).trans (n.trans capt.count)),
    a.trans low,b.trans (congrArg (· + 576#64) low)⟩,?_,?_⟩
  · rw [prepared,u,init.pc,BitVec.add_assoc];rfl
  · have stack : (starting s).reg 2 = (layoutAt o).low := p.trans origin
    have memory : (starting s).mem = s.mem := m
    rw [prepared,h,init.memory,stack,memory]
    rfl

theorem PreparedState.holds {o s t : CPU} (done : PreparedState o s t)
    (v : Placement (layoutAt o) (header o) (output o) (oneLiteral o.pc))
    (one : literal s.mem (oneLiteral o.pc).base) :
    Holds t.mem ((layoutAt o).address false) G1.zero := by
  rw [done.memory]
  exact installed v one

#print axioms init_grants
#print axioms prepare_effect
#print axioms PreparedState.holds

end Crypto.BlsAggregate.RISCV64
