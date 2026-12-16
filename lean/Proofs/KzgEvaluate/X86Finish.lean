import Proofs.KzgEvaluate.X86Tail
import Proofs.KzgBatchInverse.X86Finish
namespace Crypto.Kzg.Evaluate.X86_64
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

open Crypto.Kzg.BatchInverse.X86_64 (restore_split success leaveFrame success_bytes zero_effect ReadWord Returned restore_data restore_public)
theorem Ready.saveArea (h : Ready c s) (p : Address) (hp : c.frame.savedArea.Contains p) :
    c.frame.area.Contains p :=
  h.layout.good.inside _ _ (by simp only [Context.frame,layoutAt,Stack.bytes]; decide) p hp

structure AtExit (c : Context) (s : Cpu) : Prop where
  running : Running c s
  pc : s.rip = c.base + 641#64

structure Answer (c : Context) (s : Cpu) : Prop where
  atEnd : AtExit c s
  output : BatchInverse.residue (view s) c.req.result = FrInverse.encodeValue (c.req.answer (view c.entry))
  intact : s.mem.readSize .q (c.entry.regs.get .rsp) =
    c.entry.mem.readSize .q (c.entry.regs.get .rsp)
structure Link (c : Context) : Prop where
  canonicalPC : canonical (c.entry.mem.readSize .q (c.entry.regs.get .rsp)) = true
  read : ReadWord c.auth (c.entry.regs.get .rsp)
  frozen : ∀ i < 8, ¬ c.auth.writable (c.entry.regs.get .rsp + BitVec.ofNat 64 i)

variable {es : List Event}

theorem Answer.returned (a : Answer c s) (k : Link c) :
    Returned c.entry (zeroed s) (exitState s) := by
  exact exit_effect a.atEnd.running.active.saved a.atEnd.running.active.ready.layout.good a.atEnd.running.regs.stack a.atEnd.running.live k.canonicalPC a.intact

theorem Answer.reads (a : Answer c s) (k : Link c) :
    ∀ i < 56, canonical ((zeroed s).regs.get .rsp+72#64+BitVec.ofNat 64 i) = true ∧
      c.auth.readable ((zeroed s).regs.get .rsp+72#64+BitVec.ofNat 64 i) := by
  intro i hi
  have h := a.atEnd.running.active.ready
  have anchor : (zeroed s).regs.get .rsp+72#64 = c.entry.regs.get .rsp - 48#64 := by
    rw [(zero_effect s a.atEnd.running.live).2.1,a.atEnd.running.regs.stack]
    change c.entry.regs.get .rsp - 120#64 + 72#64 = _
    bv_omega
  rw [anchor]
  by_cases short : i < 48
  · have z := h.read _ (.inr (h.saveArea _
      (caller_region_contains_offset _ (save_valid h.layout.good) i short)))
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

theorem Answer.exit_path (a : Answer c s) (k : Link c) :
    c.Path s (parentTrace leave s) (exitState s) := by
  refine Walk.main (fragment_replay (fragments c.adx).leaveOK a.atEnd.pc a.atEnd.running.active.ready.code
    a.atEnd.running.active.ready.rights ?_ (a.returned k).live)
  rw [finish_same,restore_split,data_grants_append]
  exact ⟨by rw [success_bytes];exact ⟨⟨[],rfl,by simp⟩,trivial⟩,
    restore_data _ _ (zero_effect _ a.atEnd.running.live).2.2.2 (a.reads k)⟩

theorem zero_pc (s : Cpu) (live : s.ms = none) : (zeroed s).rip = s.rip + 2#64 := by
  exact BatchInverse.X86_64.zero_pc s live

theorem exit_public (same : Public c d) (a : Answer c s) (b : Answer d t) :
    parentTrace leave s = parentTrace leave t ∧ (parentTrace leave s).length ≤ 16 := by
  have pc : s.rip = t.rip := by rw [a.atEnd.pc,b.atEnd.pc,same.base]
  have sp : s.regs.get .rsp = t.regs.get .rsp := by exact a.atEnd.running.regs.stack.trans ((congrArg Stack.low same.stack).trans b.atEnd.running.regs.stack.symm)
  have ok : parentTrace success s = parentTrace success t := by
    rw [success_bytes]
    simp only [parentTrace,pc]
    rfl
  have left := zero_effect _ a.atEnd.running.live
  have right := zero_effect _ b.atEnd.running.live
  have tail := restore_public (zeroed s) (zeroed t) left.2.2.2 right.2.2.2
    (by rw [zero_pc _ a.atEnd.running.live,zero_pc _ b.atEnd.running.live,pc])
    (by rw [left.2.1,right.2.1,sp])
  constructor
  · rw [finish_same,restore_split,trace_cat,trace_cat,ok];exact congrArg _ tail
  · rw [Crypto.BlsG1Mul.Standard.X86_64.parent_trace_length];decide +kernel

structure Result (s t : Cpu) : Prop where
  output : BatchInverse.residue (view t) (request s).result = FrInverse.encodeValue ((request s).answer (view s))
  status : t.regs.get .rax = 0#64
  pc : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp+8#64
  live : t.ms = none
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)

theorem Answer.result (a : Answer c s) (k : Link c) : Result c.entry (exitState s) := by
  have h := a.returned k
  have z := zero_effect _ a.atEnd.running.live
  refine ⟨?_,h.status.trans z.1,h.pc,h.stack,h.live,h.saved⟩
  unfold view
  rw [h.memory,z.2.2.1]
  exact a.output


end Crypto.Kzg.Evaluate.X86_64
