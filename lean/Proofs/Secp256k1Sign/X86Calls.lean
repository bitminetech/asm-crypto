import Proofs.Secp256k1Sign.X86CallCode
import Proofs.X86_64.Memory64

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open ECDH.X86_64 (parentTrace DataGrants)
open Crypto.ChaCha20.X86_64 renaming execute → runOps

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

structure Entered (os : SignImage.X86_64.System) (i : Fin 16) (base : Val) (s t : Cpu) : Prop where
  target : t.rip = base + destination os (armX86Operation i)
  link : t.mem.readSize .q (t.regs.get .rsp) = base + BitVec.ofNat 64 (site i) + 5#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (site i) + 5#64)
  live : t.ms = none
  saved : ∀ r : GPR, r ≠ .rsp → t.regs.get r = s.regs.get r

def enter (os) (i : Fin 16) (s : Cpu) := runOps [transfer os i] s

theorem transfer_effect (os) (i : Fin 16) {s : Cpu} {base : Val}
    (pc : s.rip = base + BitVec.ofNat 64 (site i)) (live : s.ms = none)
    (dst : canonical (base + destination os (armX86Operation i)) = true) :
    Entered os i base s (enter os i s) := by
  have addr : s.rip + 5#64 + (destination os (armX86Operation i) - BitVec.ofNat 64 (site i) - 5#64) =
      base + destination os (armX86Operation i) := by bv_omega
  simp only [enter,runOps,transfer,List.foldl_cons,List.foldl_nil]
  rw [step_call_rel _ live (addr.symm ▸ dst),addr,pc]
  refine ⟨rfl,?_,?_,rfl,live,?_⟩
  · change (s.mem.writeSize .q (s.regs.get .rsp - 8#64) _).readSize .q
      ((s.regs.set .rsp _).get .rsp) = _
    rw [Regs.get_set_same]
    exact Crypto.X86_64.read64_write64 _ _ _
  · exact Regs.get_set_same s.regs .rsp (s.regs.get .rsp - 8#64)
  · intro r h
    exact Regs.get_set_ne s.regs .rsp r (s.regs.get .rsp - 8#64) (Ne.symm h)

theorem transfer_public (os) (i : Fin 16) {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    parentTrace [transfer os i] s = parentTrace [transfer os i] t := by
  simp [transfer,parentTrace,ECDH.X86_64.observes,Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,pc,sp]

theorem transfer_replay (os) (i : Fin 16) {s : Cpu} {base : Val} {a : Authority}
    (pc : s.rip = base + BitVec.ofNat 64 (site i)) (live : s.ms = none)
    (dst : canonical (base + destination os (armX86Operation i)) = true)
    (code : BoundCode os base a s)
    (slot : ∀ p, DataByte ⟨true, s.regs.get .rsp - 8#64, 8⟩ p → canonical p = true ∧ a.writable p) :
    LinkedReplay (family os base) a s (parentTrace [transfer os i] s) (enter os i s) := by
  have data : DataGrants a [transfer os i] s := by
    refine ⟨⟨[⟨true,s.regs.get .rsp - 8#64,8⟩],rfl,?_⟩,trivial⟩
    intro e h
    obtain rfl := List.mem_singleton.mp h
    exact slot
  exact fragment_replay (transfer_checked os i) pc code.loaded code.rights data
    (transfer_effect os i pc live dst).live

end Crypto.Secp256k1.Sign.X86_64
