import Proofs.Secp256k1Sign.ARMInitTrace

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open ECDH.ARM64 (Reads run_append)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

set_option maxHeartbeats 4800000
set_option maxRecDepth 35000

attribute [local irreducible] runDecoded decodedEvents


open Crypto.ARM64.Linked (LinkedExecution)

def privateState (s : State) := runDecoded (storeWords 424) s
def digestState (s : State) := runDecoded digestCode (privateState s)

theorem initial_replay {os base s} (h : SeedInputs s)
    (pc : s.pc = base + 124#64)
    (code : (program os base ()).CodeLoaded s.mem) (live : s.status = .Running)
    (access : ConstantAccess (materialState s))
    (pool : s.readReg64 .x26 = primePool base + 104#64)
    (apart : TableApart (s.sp) (primePool base))
    (table : SourceTable s.mem (primePool base)) :
    LinkedExecution (program os base) s (initialEvents s) (initialState s) := by
  have p : Staged 424 s (privateState s) := store_effect 424 s h.secret
  have q : Digested (privateState s) (digestState s) := digest_effect h.digest
  have mid : (privateState s).pc = base + 136#64 := by rw [p.pc,pc,BitVec.add_assoc];rfl
  have high : (digestState s).pc = base + 200#64 := by rw [q.pc,mid,BitVec.add_assoc];rfl
  have first := private_store_replay pc code live h.secret
  have second := digest_replay mid (first.keeps_code code) h.digest
  have ready := initialize_signer h pc pool apart table access
  have front := first.append second
  have live' : (runDecoded seedBlock (digestState s)).status = .Running := by
    have live := ready.live
    simp only [initialState,materialState,thirdState,secondState,scalarState,seedScalarSetup,run_append] at live
    simp only [seedBlock,digestState,privateState,run_append]
    exact live
  have last := seed_block_replay high (front.keeps_code code) live'
  have path := front.append last
  simp only [initialState,initialEvents,materialState,thirdState,secondState,scalarState,
    seedScalarSetup,seedBlock,digestState,privateState,decodedEvents_append,run_append,List.append_assoc] at path ⊢
  exact path

end Crypto.Secp256k1.Sign.ARM64
