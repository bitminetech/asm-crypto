import Proofs.KzgBatchInverse.X86Rights

namespace Crypto.Kzg.BatchInverse.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace callAt)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)
open Crypto.X86_64 (DataByte)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open Crypto.Keccak256 (byteLength)




open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)

open Crypto.Poly1305.X86_64 (localAccesses data_grants_append execute_append loadWord saveWord load_word_effect)
open Crypto.ARM64.Imported (DataAccess)
theorem word_grants (k : Transfer) (s : Cpu) (off : Val) (len : Nat) (a : Authority)
    (live : s.ms = none)
    (r : ReadWord a (k.source (s.regs.get .rsp) + off))
    (w : WriteWord a (k.dest (s.regs.get .rsp) (s.regs.get .r15) + off)) :
    DataGrants a (oneWord k off len) s := by
  let p := k.source (s.regs.get .rsp) + off
  let q := k.dest (s.regs.get .rsp) (s.regs.get .r15) + off
  cases k <;> refine ⟨⟨[⟨false,p,8⟩],?_,word_grant a false p r⟩,
    ⟨[⟨true,q,8⟩],?_,word_grant a true q w⟩,trivial⟩
  all_goals
    try rw [load_word_effect _ _ _ _ _ live]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,p,q,Transfer.source,Transfer.dest,
      loadWord,saveWord,Crypto.ChaCha20.X86_64.fromReg,Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes,BitVec.add_assoc]

theorem block_grants (k : Transfer) (s : Cpu) (a : Authority) (live : s.ms = none)
    (r : ∀ j < 4, ReadWord a (k.source (s.regs.get .rsp) + BitVec.ofNat 64 (8*j)))
    (w : ∀ j < 4, WriteWord a (k.dest (s.regs.get .rsp) (s.regs.get .r15) + BitVec.ofNat 64 (8*j))) :
    DataGrants a (copyBlock k) s := by
  simp only [copyBlock,data_grants_append,execute_append]
  rw [move_effect _ _ 0#64 _ live,move_effect _ _ 8#64 _ (by exact live),
    move_effect _ _ 16#64 _ (by exact live)]
  exact ⟨⟨⟨word_grants k _ _ _ a live (r 0 (by decide)) (w 0 (by decide)),
    word_grants k _ _ _ a live (r 1 (by decide)) (w 1 (by decide))⟩,
    word_grants k _ _ _ a live (r 2 (by decide)) (w 2 (by decide))⟩,
    word_grants k _ _ _ a live (r 3 (by decide)) (w 3 (by decide))⟩

end Crypto.Kzg.BatchInverse.X86_64
