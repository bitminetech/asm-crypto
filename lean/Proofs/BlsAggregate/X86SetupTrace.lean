import Proofs.BlsAggregate.X86InitTrace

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

theorem select_grants (a : Authority) (u : Cpu) : DataGrants a selectBuffers u :=
  ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem select_public (s t : Cpu) (l : s.ms = none) (r : t.ms = none) (pc : s.rip = t.rip) :
    parentTrace selectBuffers s = parentTrace selectBuffers t := by
  simp only [selectBuffers,parentTrace,move_effect,l,r,pc]
  rfl

theorem setup_trace (s : Cpu) :
    parentTrace setup s = (s.rip,firstSignature,[]) ::
      (parentTrace initCode (X86.step firstSignature s) ++
        parentTrace selectBuffers (initDone (X86.step firstSignature s))) := by
  rw [setup_bytes,parentTrace,parent_trace_append,init_run]
  rfl

theorem setup_data {base : Val} {s : Cpu} {a : Authority} (live : s.ms = none) (pc : s.rip = base + 40#64)
    (r : InitRights a base (s.regs.get .rsp)) : DataGrants a setup s := by
  obtain ⟨_,_,_,pos,_,stack,l⟩ := first_effect s live
  rw [setup_bytes,DataGrants,data_grants_append]
  exact ⟨⟨[],rfl,by simp⟩,init_data (base := base) l (by rw [pos,pc,BitVec.add_assoc];rfl)
    (by rw [stack];exact r),select_grants a _⟩

theorem setup_public {base : Val} {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = base + 40#64) (pt : t.rip = base + 40#64) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    parentTrace setup s = parentTrace setup t := by
  obtain ⟨_,_,_,pos,_,stack,l⟩ := first_effect s ls
  obtain ⟨_,_,_,pot,_,stt,r⟩ := first_effect t lt
  obtain ⟨eq,pp,lx,ly⟩ := init_public (base := base) l r (by rw [pos,pc,BitVec.add_assoc];rfl)
    (by rw [pot,pt,BitVec.add_assoc];rfl) (by rw [stack,stt,sp])
  rw [setup_trace s,setup_trace t]
  exact congrArg₂ List.cons (by rw [pc,pt]) (congrArg₂ List.append eq (select_public _ _ lx ly pp))

#print axioms select_grants
#print axioms select_public
#print axioms setup_trace
#print axioms setup_data
#print axioms setup_public

end Crypto.BlsAggregate.X86_64
