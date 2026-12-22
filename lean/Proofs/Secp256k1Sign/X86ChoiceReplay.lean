import Proofs.Secp256k1Sign.X86ExitAccess
import Proofs.Secp256k1Sign.X86Choice
import Proofs.Secp256k1Sign.X86PointArgs

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Baseline (Authority)
open ECDH.X86_64 (DataGrants data_grants_append parentTrace)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (dataEvents DataPermitted data_grants_of_events localAccesses loadWord execute_append)

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Secp256k1.PublicKey (orderWords)

open ECDH.X86_64 (trace_append)

attribute [local irreducible] runOps parentTrace

def packAndSelect := packCode ++ selectCode

theorem pack_grants {a : Authority} {s : Cpu} (live : s.ms = none)
    (read : Allowed a false (s.regs.get .rsp + 808#64))
    (write : Allowed a true (s.regs.get .rsp + 744#64)) : DataGrants a packCode s := by
  have f := fetch_effect s 808 live
  rw [packCode,data_grants_append]
  refine ⟨fetch_grants _ live read,store_grants _ f.live ?_⟩
  rw [f.saved .rsp (by decide) (by decide) (by decide) (by decide)]
  exact write

theorem selection_grants (a : Authority) (s : Cpu) : DataGrants a selectCode s :=
  ⟨⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,⟨[],rfl,by simp⟩,trivial⟩

theorem choice_replay {os a base s old nonce rr} (h : SelectionInput s old nonce rr)
    (pc : s.rip = base + 0x725#64)
    (code : BoundCode os base a s)
    (read : Allowed a false (s.regs.get .rsp + 808#64))
    (write : Allowed a true (s.regs.get .rsp + 744#64)) :
    LinkedReplay (family os base) a s (parentTrace packAndSelect s) (runOps packAndSelect s) := by
  have p := pack_effect s h.live
  have ok := block_checked os (off := 0x725) (by decide +kernel) (store_bytes os).2.2.2.2
  have front := fragment_replay ok pc code.loaded code.rights (pack_grants h.live read write) p.live
  have next : (runOps packCode s).rip = base + 0x765#64 := by rw [p.pc,pc,BitVec.add_assoc];rfl
  have checked := block_checked os (off := 0x765) (by decide +kernel) (pick_bytes os).2
  have q := selection_effect (p.selection h)
  have bound := front.keeps_code ⟨code.rights.code,code.rights.separate⟩ code.loaded
  rw [packAndSelect,trace_append,execute_append]
  exact front.append (fragment_replay checked next bound code.rights (selection_grants _ _) q.live)

theorem choice_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (vs : s.ms = none) (vt : t.ms = none) :
    parentTrace packAndSelect s = parentTrace packAndSelect t := by
  have p := pack_effect s vs
  have q := pack_effect t vt
  have hk := (pick_public (s := runOps packCode s) (t := runOps packCode t)
    (by rw [p.pc,q.pc,pc]) p.live q.live).2
  rw [packAndSelect,trace_append _ _ s,trace_append _ _ t]
  change _ ++ parentTrace (qualify ++ pick) _ = _ ++ parentTrace (qualify ++ pick) _
  rw [hk]
  apply congrArg (· ++ _)
  have f := fetch_effect s 808 vs
  have g := fetch_effect t 808 vt
  have pair := fetch_public 808 pc sp vs vt
  have fs := f.saved .rsp (by decide) (by decide) (by decide) (by decide)
  have gs := g.saved .rsp (by decide) (by decide) (by decide) (by decide)
  have store := store_public 744 (s := runOps (fetchWords 808) s) (t := runOps (fetchWords 808) t)
    (by rw [f.pc,g.pc,pc]) (by rw [fs,gs,sp]) f.live g.live
  rw [packCode,trace_append _ _ s,trace_append _ _ t,pair,store]

end Crypto.Secp256k1.Sign.X86_64
