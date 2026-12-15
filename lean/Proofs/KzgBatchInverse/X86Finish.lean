import Proofs.KzgBatchInverse.X86Body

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



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read)

variable {c d : Context} {s t : Cpu}

open Crypto.Poly1305.X86_64 (data_grants_append)
open Crypto.X86_64 (byteView_read64 savedReg)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsG1Add.Standard.X86_64 (clearEax clear_register)

structure Link (c : Context) : Prop where
  canonicalPC : canonical (c.entry.mem.readSize .q (c.entry.regs.get .rsp)) = true
  read : ReadWord c.auth (c.entry.regs.get .rsp)
  frozen : ∀ i < 8, ¬ c.auth.writable (c.entry.regs.get .rsp + BitVec.ofNat 64 i)

variable {es : List Event}

theorem Answer.returned (a : Answer c s) (k : Link c) (path : c.Path c.entry es s) :
    Returned c.entry (zeroed s) (exitState s) := by
  apply exit_effect a.regs.active.saved a.regs.layout.good a.regs.stack a.regs.live k.canonicalPC
  rw [byteView_read64,byteView_read64]
  apply read64_eq_of_cells
  intro j
  have eq := path.keeps_unwritable _ (k.frozen j.val j.isLt)
  simp only [byteView,Arm64.Memory.ofFn,eq]

theorem Answer.reads (a : Answer c s) (k : Link c) :
    ∀ i < 56, canonical ((zeroed s).regs.get .rsp+72#64+BitVec.ofNat 64 i) = true ∧
      c.auth.readable ((zeroed s).regs.get .rsp+72#64+BitVec.ofNat 64 i) := by
  intro i hi
  have h := a.regs.ready
  have anchor : (zeroed s).regs.get .rsp+72#64 = c.entry.regs.get .rsp - 48#64 := by
    rw [(zero_effect s a.regs.live).2.1,a.regs.stack]
    change c.entry.regs.get .rsp - 120#64 + 72#64 = _
    bv_omega
  rw [anchor]
  by_cases short : i < 48
  · have z := h.read _ (.inr (.inr (h.saveArea _
      (caller_region_contains_offset _ (save_valid h.layout.good) i short))))
    rw [h.layout.good.saved_eq] at z
    exact z
  · have fit : i - 48 < 8 := by omega
    have eq : c.entry.regs.get .rsp - 48#64 + BitVec.ofNat 64 i =
        c.entry.regs.get .rsp + BitVec.ofNat 64 (i - 48) := by
      rw [show i = 48 + (i-48) by omega]
      rw [BitVec.ofNat_add,Nat.add_sub_cancel_left]
      bv_omega
    rw [eq]
    exact k.read _ fit

theorem Answer.leave (a : Answer c s) (k : Link c) (path : c.Path c.entry es s) :
    c.Path s (parentTrace restore s) (exitState s) := by
  refine .main (fragment_replay (fragments c.adx).restoreOK a.regs.pc a.regs.ready.code
    a.regs.ready.rights ?_ (a.returned k path).live)
  rw [restore_split,data_grants_append]
  exact ⟨by rw [success_bytes];exact ⟨⟨[],rfl,by simp⟩,trivial⟩,
    restore_data _ _ (zero_effect _ a.regs.live).2.2.2 (a.reads k)⟩

theorem zero_pc (s : Cpu) (live : s.ms = none) : (zeroed s).rip = s.rip + 2#64 := by
  simp only [zeroed,success_bytes,clearEax,execute,List.foldl_cons,List.foldl_nil,clear_register _ _ live]

theorem exit_public (same : Public c d) (a : Answer c s) (b : Answer d t) :
    parentTrace restore s = parentTrace restore t ∧ (parentTrace restore s).length ≤ 16 := by
  have pc : s.rip = t.rip := by rw [a.regs.pc,b.regs.pc,same.base]
  have sp : s.regs.get .rsp = t.regs.get .rsp := by rw [a.regs.stack,b.regs.stack,same.stack]
  have ok : parentTrace success s = parentTrace success t := by
    rw [success_bytes]
    simp only [parentTrace,pc]
    rfl
  have left := zero_effect _ a.regs.live
  have right := zero_effect _ b.regs.live
  have tail := restore_public (zeroed s) (zeroed t) left.2.2.2 right.2.2.2
    (by rw [zero_pc _ a.regs.live,zero_pc _ b.regs.live,pc])
    (by rw [left.2.1,right.2.1,sp])
  constructor
  · rw [restore_split,trace_cat,trace_cat,ok];exact congrArg _ tail
  · rw [Crypto.BlsG1Mul.Standard.X86_64.parent_trace_length];decide +kernel

end Crypto.Kzg.BatchInverse.X86_64
