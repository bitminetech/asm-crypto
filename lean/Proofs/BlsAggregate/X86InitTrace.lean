import Proofs.BlsAggregate.X86StoreTrace

set_option maxRecDepth 24000
set_option maxHeartbeats 390000
namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule Family)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append execute_append move_effect)
open Crypto.X86_64 (DataByte)

def Writes (a : Authority) (dst : Val) (n : Nat) : Prop :=
  ∀ i < n, ∀ p, DataByte ⟨true,dst + BitVec.ofNat 64 (8 * i),8⟩ p → canonical p = true ∧ a.writable p

structure InitRights (a : Authority) (base sp : Val) : Prop where
  read : ∀ i < 6, ∀ p, DataByte ⟨false,base + 37832#64 + BitVec.ofNat 64 (8 * i),8⟩ p →
    canonical p = true ∧ a.readable p
  x : Writes a sp 6
  imag : Writes a (sp + 48#64) 6
  y : Writes a (sp + 96#64) 6
  tail : Writes a (sp + 144#64) 18

structure InitStages (base : Val) (s : Cpu) : Prop where
  x : StoreFrame s (putX s) 57
  imag : StoreFrame (putX s) (initX s) 49
  next : (initX s).rip = base + 149#64
  y : StoreFrame (initX s) (putY s) 58
  tail : StoreFrame (putY s) (initDone s) 136

theorem stages {base : Val} {s : Cpu} (live : s.ms = none) (pc : s.rip = base + 43#64) :
    InitStages base s := by
  have x : StoreFrame s (putX s) 57 := one_frame .infinityX base s live pc
  have xz : StoreFrame (putX s) (initX s) 49 := zero_frame .infinityX _ x.live
  have next : (initX s).rip = base + 149#64 := by
    rw [xz.pc,x.pc,pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  have y : StoreFrame (initX s) (putY s) 58 := one_frame .infinityY base _ xz.live next
  exact ⟨x,xz,next,y,zero_frame .infinityYZ _ y.live⟩

theorem init_data {base : Val} {s : Cpu} {a : Authority} (live : s.ms = none) (pc : s.rip = base + 43#64)
    (r : InitRights a base (s.regs.get .rsp)) : DataGrants a initCode s := by
  have m := stages live pc
  have x := one_grants .infinityX base a s live pc r.read r.x
  have ix := zero_grants .infinityX a (putX s) m.x.live (by rw [m.x.sp];exact r.imag)
  have y := one_grants .infinityY base a (initX s) m.imag.live m.next r.read (by
    simp only [OneSite.destination,m.imag.sp,m.x.sp];exact r.y)
  have yz := zero_grants .infinityYZ a (putY s) m.y.live (by rw [m.y.sp,m.imag.sp,m.x.sp];exact r.tail)
  simp only [initCode,data_grants_append,execute_append]
  exact ⟨⟨⟨x,ix⟩,y⟩,yz⟩

theorem init_public {base : Val} {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = base + 43#64) (pt : t.rip = base + 43#64) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    parentTrace initCode s = parentTrace initCode t ∧ (initDone s).rip = (initDone t).rip ∧
      (initDone s).ms = none ∧ (initDone t).ms = none := by
  have a := stages ls pc
  have b := stages lt pt
  have x := one_observations_public .infinityX base s t pc pt ls lt sp
  have ix := zero_observations_public .infinityX (putX s) (putX t) a.x.live b.x.live
    (by rw [a.x.pc,b.x.pc,pc,pt]) (by rw [a.x.sp,b.x.sp,sp])
  have y := one_observations_public .infinityY base (initX s) (initX t) a.next b.next a.imag.live b.imag.live
    (by rw [a.imag.sp,b.imag.sp,a.x.sp,b.x.sp,sp])
  have yz := zero_observations_public .infinityYZ (putY s) (putY t) a.y.live b.y.live
    (by rw [a.y.pc,b.y.pc,a.next,b.next]) (by rw [a.y.sp,b.y.sp,a.imag.sp,b.imag.sp,a.x.sp,b.x.sp,sp])
  refine ⟨?_,by rw [a.tail.pc,b.tail.pc,a.y.pc,b.y.pc,a.next,b.next],a.tail.live,b.tail.live⟩
  simp only [initCode,parent_trace_append,execute_append]
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append x ix) y) yz

#print axioms stages
#print axioms init_data
#print axioms init_public

end Crypto.BlsAggregate.X86_64
