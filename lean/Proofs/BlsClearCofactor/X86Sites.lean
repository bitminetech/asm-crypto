import Proofs.BlsClearCofactor.X86Calls
import Proofs.BlsClearCofactor.X86Args

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsClearCofactor.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsClearCofactorImage
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.BlsFp2Add.X86_64 (lea_reg)
abbrev Trace := List Event

theorem setup_grants (a : Authority) (s : Cpu) (o : Crypto.BlsClearCofactor.Op) :
    DataGrants a (setup o) s := by
  cases o with
  | add | signed => exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  | psi | neg | double => exact ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩
  | psi2 => exact ⟨⟨[],rfl,by simp⟩,trivial⟩

theorem setup_public (o : Crypto.BlsClearCofactor.Op) {s t : Cpu}
    (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none) :
    parentTrace (setup o) s = parentTrace (setup o) t := by
  cases o <;> simp only [setup,arg,parentTrace,lea_reg,ls,lt,pc] <;> rfl

variable [FeatureProfile]
def atIndex (base : Val) (i : Nat) := base + BitVec.ofNat 64 (startOffset i)
def target (base : Val) (k : Callee) := base + BitVec.ofInt 64 (delta k)
def prepare (base : Val) (n : Site) (s : Cpu) :=
  called base (callOffset n) (delta (op n).callee) (execute (setup (op n)) s)

def prefixEvents (n : Site) (s : Cpu) : Trace := parentTrace (setup (op n)) s ++
  [(s.rip + BitVec.ofNat 64 (callOffset n - startOffset n.val),jump n,[⟨true,s.regs.get .rsp-8#64,8⟩])]

theorem site {base : Val} {auth : Authority} (n : Site) (s : Cpu)
    (pc : s.rip = atIndex base n.val) (live : s.ms = none)
    (dest : canonical (target base (op n).callee) = true)
    (code : loaded instructions base s) (authority : CodeAuthority instructions base auth)
    (write : ∀ p, DataByte ⟨true,s.regs.get .rsp-8#64,8⟩ p → canonical p = true ∧ auth.writable p) :
    LinkedReplay (family base) auth s (prefixEvents n s) (prepare base n s) := by
  obtain ⟨checked,dec,_,fits,limit,small⟩ := sites n
  have a := setup_effect n s live
  have path := fragment_replay checked pc code authority (setup_grants _ _ _) a.live
  have next : (execute (setup (op n)) s).rip = base + BitVec.ofNat 64 (callOffset n) := by
    rw [a.pc,pc,atIndex,BitVec.add_assoc,←BitVec.ofNat_add,Nat.add_sub_of_le fits]
  have follow := child_call_replay (execute (setup (op n)) s) (callOffset n) (delta (op n).callee)
    next a.live dest (path.keeps_code ⟨authority.code,authority.separate⟩ code) authority dec
    (by rw [boundary.2.2.2];exact limit) small (by rw [a.stack];exact write)
  rw [a.pc,a.stack] at follow
  exact path.append follow

#print axioms site
end Crypto.BlsClearCofactor.X86_64
