import Proofs.BlsAggregate.X86Entry
import Proofs.BlsAggregate.X86Init

set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsAggregate.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsG2Uncompress (infinityStores)
open Crypto.BlsG2Mul (Holds)
open EthLib.Cryptography.Bls (G1)

structure Registers (o : Cpu) (i : Nat) (side : Bool) (s : Cpu) : Prop where
  stack : s.regs.get .rsp = (layoutAt o).low
  destination : s.regs.get .rbp = (output o).base
  cursor : s.regs.get .r12 = ((header o).slot i).base
  count : s.regs.get .r13 = (header o).remaining i
  left : s.regs.get .r14 = (layoutAt o).address side
  right : s.regs.get .r15 = (layoutAt o).address (!side)

def starting (s : Cpu) := X86.step firstSignature s
def prepared (s : Cpu) := execute selectBuffers (initDone (starting s))

structure PreparedState (o s t : Cpu) : Prop where
  regs : Registers o 0 false t
  pc : t.rip = o.rip + 354#64
  memory : (byteView t.mem) = infinityStores (byteView s.mem) (layoutAt o).low (oneLiteral o.rip).base
  live : t.ms = none

theorem prepared_code (s : Cpu) : execute setup s = prepared s := by
  rw [setup_bytes,show firstSignature :: (initCode ++ selectBuffers) =
    [firstSignature] ++ (initCode ++ selectBuffers) from rfl,execute_append,execute_append,init_run]
  rfl

theorem init_grants (o : Cpu)
    (v : Placement (layoutAt o) (header o) (output o) (oneLiteral o.rip)) :
    InitGrants o.rip (layoutAt o).low := by
  have x := v.window 0 48 (by decide)
  simp only [BitVec.add_zero] at x
  have y := v.window 96 48 (by decide)
  exact ⟨v.poolValid,x.1,y.1,x.2,y.2⟩

theorem prepare_effect (o s : Cpu) (capt : Captured o s) (ne : (header o).count ≠ 0)
    (v : Placement (layoutAt o) (header o) (output o) (oneLiteral o.rip))
    : PreparedState o s (prepared s) := by
  have pc := capt.pc
  rw [if_neg ne] at pc
  have origin : s.regs.get .rsp = (layoutAt o).low := capt.stack
  obtain ⟨k,n,o',r,m,p,l⟩ := first_effect s capt.live
  have pos : (starting s).rip = o.rip + 43#64 := by rw [starting,r,pc,BitVec.add_assoc];rfl
  have access := init_grants o v
  have mid : (starting s).regs.get .rsp = (layoutAt o).low := p.trans origin
  rw [← mid] at access
  have init := init_effect o.rip (starting s) l pos access
  obtain ⟨a,b,d,f,e,h,q,u,z⟩ := select_effect (initDone (starting s)) init.frame.live
  have low := init.frame.sp.trans mid
  have adr : (starting s).regs.get .r12 = ((header o).slot 0).base := by
    rw [starting,k,capt.offset,capt.source,BitVec.add_comm]
    simp only [Header.slot,Header.region,Crypto.HMACSHA256.regionSlice,Nat.mul_zero,Nat.add_zero]
    rfl
  refine ⟨⟨q.trans low,e.trans ((init.frame.saved .rbp (.inl rfl)).trans (o'.trans capt.output)),
    d.trans ((init.frame.saved .r12 (.inr (.inl rfl))).trans adr),
    f.trans ((init.frame.saved .r13 (.inr (.inr rfl))).trans (n.trans capt.count)),
    a.trans low,b.trans (congrArg (· + 576#64) low)⟩,?_,?_,z⟩
  · rw [prepared,u,init.pc,BitVec.add_assoc];rfl
  · have stack : (starting s).regs.get .rsp = (layoutAt o).low := p.trans origin
    have memory : (starting s).mem = s.mem := m
    rw [prepared,h,init.memory,stack,memory]
    rfl

theorem PreparedState.holds {o s t : Cpu} (done : PreparedState o s t)
    (v : Placement (layoutAt o) (header o) (output o) (oneLiteral o.rip))
    (one : literal (byteView s.mem) (oneLiteral o.rip).base) :
    Holds (byteView t.mem) ((layoutAt o).address false) G1.zero := by
  rw [done.memory]
  exact installed v one

#print axioms prepared_code
#print axioms init_grants
#print axioms prepare_effect
#print axioms PreparedState.holds

end Crypto.BlsAggregate.X86_64
