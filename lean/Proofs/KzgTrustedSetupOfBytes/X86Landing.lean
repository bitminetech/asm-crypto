import Proofs.KzgTrustedSetupOfBytes.Resources
import Proofs.KzgTrustedSetupOfBytes.X86Dispatch
import Proofs.BlsMillerLoop.Alignment
import Proofs.BlsPairingCheck.Write
import Proofs.BlsHashToG2Point.X86Push
import Proofs.KzgTrustedSetupOfBytes.X86After

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout v} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgTrustedSetupOfBytes.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Series} {n : Nat} {i : Fin c.count}
open Wrapper (setupPC loopPC callPC returnPC argsPC nextPC bumpPC)


open Wrapper (target call callPush)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)

def landed (base : Val) (fast : Bool) (c : Series) (s : Cpu) :=
  { s with regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
           mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (returnPC c))
           rip := target c fast base }

theorem AtCall.authority (p : Entry l base fast auth a) (h : AtCall l base a s c i) :
    PermittedAccesses auth s (call c fast) (callPush s) := by
  constructor
  · rintro _ ⟨j,hj,rfl⟩
    change j < 5 at hj
    change canonical (s.rip + BitVec.ofNat 64 j) = true ∧ auth.executable (s.rip + BitVec.ofNat 64 j)
    rw [h.pc,BitVec.add_assoc,← BitVec.ofNat_add]
    have fit : callPC c + 5 ≤ byteLength (instructions fast) := by
      cases c <;> cases fast <;> decide +kernel
    exact p.code.code _ (by omega)
  · intro a hit pnt inside
    have eq := List.mem_singleton.mp hit
    subst a
    rw [h.progress.regs.sp] at inside
    exact p.push pnt inside

theorem AtCall.run (p : Entry l base fast auth a) (h : AtCall l base a s c i)
    (can : canonical (target c fast base) = true) :
    LinkedReplay (profileWrapperFamily fast base) auth s
      [(s.rip,call c fast,callPush s)] (landed base fast c s) := by
  have run := Wrapper.call_replay fast c s h.pc (p.image _ h.progress.effect)
    h.progress.regs.live (h.authority p)
  rw [Wrapper.call_effect fast c s h.pc h.progress.regs.live can,(Wrapper.call_offsets c).1] at run
  exact run

structure Landed (l : Layout v) (base : Val) (fast : Bool) (a s t : Cpu) (c : Series) (i : Fin c.count) : Prop where
  pc : t.rip = target c fast base
  input : t.regs.get .rdi = (c.input l i).base
  output : t.regs.get .rsi = (c.output l i).base
  sp : t.regs.get .rsp = (stack a).child
  link : t.mem.readSize .q (t.regs.get .rsp) = base + BitVec.ofNat 64 (returnPC c)
  cursor : Cursor l t c i.val
  lagrange : t.regs.get .rbx = s.regs.get .rbx
  monomial : t.regs.get .rbp = s.regs.get .rbp
  second : t.regs.get .r12 = s.regs.get .r12
  destination : t.regs.get .r13 = s.regs.get .r13
  live : t.ms = none
  access : Retained (memory s) (memory t)
  outside : ∀ x, ¬(stack a).returnSlot.Contains x → (memory t).cells x = (memory s).cells x

theorem AtCall.land (p : Entry l base fast auth a) (h : AtCall l base a s c i) :
    Landed l base fast a s (landed base fast c s) c i := by
  have r := h.progress.regs

  have push : s.regs.get .rsp - 8#64 = (stack a).child := by rw [r.sp];rfl
  refine ⟨rfl,h.input,h.output,push,?_,⟨h.cursor.count,h.cursor.data⟩,rfl,rfl,rfl,rfl,r.live,
    BlsHashToG2Point.X86_64.Stages.byte_retained _ _,?_⟩
  · exact Crypto.X86_64.read64_write64 _ _ _
  · intro x away
    unfold memory landed
    rw [Crypto.X86_64.byteView_write64,push]
    exact BlsPairingCheck.outside_store _ _ (a := (stack a).child) (Stack.link_valid p.inputs.room) x away

theorem Landed.effect (p : Entry l base fast auth a) (h : AtCall l base a s c i) (j : Landed l base fast a s t c i) :
    Effect l.out (stack a) (memory a) (memory t) :=
  h.progress.effect.trans ⟨j.access,fun x away _ => j.outside x
    (fun hit => away (Stack.link_in p.inputs.room x hit))⟩

theorem Landed.contents (p : Entry l base fast auth a) (h : AtCall l base a s c i) (j : Landed l base fast a s t c i) :
    Contents l (memory t) := (j.effect p h).inputs p.inputs p.data

#print axioms AtCall.authority
#print axioms AtCall.run
#print axioms AtCall.land
#print axioms Landed.effect
#print axioms Landed.contents

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages
