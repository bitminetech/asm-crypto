import Proofs.BlsAggregate.ARMEntry
import Proofs.BlsAggregate.ARMInit

set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.BlsG2Uncompress (infinityStores)
open Crypto.BlsG2Mul (Holds)
open EthLib.Cryptography.Bls (G1)

structure Registers (o : State) (i : Nat) (side : Bool) (s : State) : Prop where
  stack : s.sp = (layoutAt o).low
  destination : s.readReg64 .x20 = (output o).base
  cursor : s.readReg64 .x21 = ((header o).slot i).base
  count : s.readReg64 .x22 = (header o).remaining i
  left : s.readReg64 .x23 = (layoutAt o).address side
  right : s.readReg64 .x24 = (layoutAt o).address (!side)

def starting (s : State) := runDecoded [firstSignature] s
def prepared (s : State) := runDecoded selectBuffers (initDone (starting s))

structure PreparedState (o s t : State) : Prop where
  regs : Registers o 0 false t
  pc : t.pc = o.pc + 188#64
  memory : t.mem = infinityStores s.mem (layoutAt o).low (oneLiteral o.pc).base
  live : t.status = o.status

theorem prepared_code (s : State) : runDecoded setup s = prepared s := by
  rw [setup_bytes,show firstSignature :: (initCode ++ selectBuffers) =
    [firstSignature] ++ (initCode ++ selectBuffers) from rfl,run_append,run_append,init_run]
  rfl

theorem prepare_effect (o s : State) (capt : Captured o s) (ne : (header o).count ≠ 0)
    (access : InitGrants o.pc (starting s))
    : PreparedState o s (prepared s) := by
  have pc := capt.pc
  rw [if_neg ne] at pc
  have origin : s.sp = (layoutAt o).low := capt.stack
  obtain ⟨k,n,o',m,p,r,l⟩ := first_effect s
  have pos : (starting s).pc = o.pc + 52#64 := by rw [starting,r,pc,BitVec.add_assoc];rfl
  have init := init_effect o.pc (starting s) pos access
  obtain ⟨a,b,f,d,e,h,q,u,z⟩ := select_effect (initDone (starting s))
  have low : (initDone (starting s)).sp = (layoutAt o).low := init.stack.trans (p.trans origin)
  have idx := init.regs.regs 21#5 (by decide)
  have adr : (starting s).readReg64 .x21 = ((header o).slot 0).base := by
    rw [starting,k,capt.source,capt.offset]
    simp only [Header.slot,Header.region,Crypto.HMACSHA256.regionSlice,Nat.mul_zero,Nat.add_zero]
    rfl
  refine ⟨⟨q.trans low,e.trans ((init.regs.regs 20#5 (by decide)).trans (o'.trans capt.output)),
    d.trans (idx.trans adr),f.trans ((init.regs.regs 22#5 (by decide)).trans (n.trans capt.count)),
    a.trans low,b.trans (congrArg (· + 576#64) low)⟩,?_,?_,z.trans (init.live.trans (l.trans capt.live))⟩
  · rw [prepared,u,init.pc,BitVec.add_assoc];rfl
  · have stack : (starting s).sp = (layoutAt o).low := p.trans origin
    have memory : (starting s).mem = s.mem := m
    rw [prepared,h,init.memory,stack,memory]
    rfl

theorem PreparedState.holds {o s t : State} (done : PreparedState o s t)
    (v : Placement (layoutAt o) (header o) (output o) (oneLiteral o.pc))
    (one : literal s.mem (oneLiteral o.pc).base) :
    Holds t.mem ((layoutAt o).address false) G1.zero := by
  rw [done.memory]
  exact installed v one

#print axioms prepared_code
#print axioms prepare_effect
#print axioms PreparedState.holds

end Crypto.BlsAggregate.ARM64
