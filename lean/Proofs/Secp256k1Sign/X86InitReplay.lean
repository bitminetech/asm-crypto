import Proofs.Secp256k1Sign.X86InitTrace

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
open ECDH.X86_64 (parentTrace trace_append)

set_option maxHeartbeats 4800000
set_option maxRecDepth 35000

attribute [local irreducible] runOps parentTrace


open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open ECDH.X86_64 (DataGrants)

def privateState (s : Cpu) := runOps (storeWords 424) s
def digestState (s : Cpu) := runOps digestCode (privateState s)

structure InitialGrants (a : Authority) (s : Cpu) : Prop where
  write : Allowed a true (s.regs.get .rsp + 424#64)
  read : Allowed a false ((privateState s).regs.get .rsi)
  pool : Allowed a false ((privateState s).regs.get .r15)
  block : DataGrants a seedBlock (digestState s)

theorem initial_replay {os base a s} (h : SeedInputs s)
    (pc : s.rip = base + 117#64)
    (code : BoundCode os base a s) (g : InitialGrants a s)
    (pool : s.regs.get .r15 = primePool base + 104#64)
    (apart : TableApart (s.regs.get .rsp) (primePool base))
    (table : SourceTable (byteView s.mem) (primePool base)) :
    LinkedReplay (family os base) a s (initialEvents s) (initialState s) := by
  have p : Staged 424 s (privateState s) := store_effect 424 s h.live
  have q : Digested (privateState s) (digestState s) := digest_effect h.digest
  have mid : (privateState s).rip = base + 149#64 := by rw [p.pc,pc,BitVec.add_assoc];rfl
  have high : (digestState s).rip = base + 219#64 := by rw [q.pc,mid,BitVec.add_assoc];rfl
  have first := private_store_replay pc code h.live g.write
  have second := digest_replay mid (os := os) (a := a)
    ⟨first.keeps_code ⟨code.rights.code,code.rights.separate⟩ code.loaded,code.rights⟩ h.digest g.read g.pool
  have ready := initialize_signer h pc pool apart table
  have front := first.append second
  have live' : (runOps seedBlock (digestState s)).ms = none := by
    have live := ready.live
    simp only [initialState,materialState,thirdState,secondState,scalarState,seedScalarSetup,execute_append] at live
    simp only [seedBlock,digestState,privateState,execute_append]
    exact live
  have last := seed_block_replay high (os := os) (a := a)
    ⟨front.keeps_code ⟨code.rights.code,code.rights.separate⟩ code.loaded,code.rights⟩ g.block live'
  have path := front.append last
  simp only [initialState,initialEvents,materialState,thirdState,secondState,scalarState,
    seedScalarSetup,seedBlock,digestState,privateState,trace_append,execute_append,List.append_assoc] at path ⊢
  exact path

end Crypto.Secp256k1.Sign.X86_64
