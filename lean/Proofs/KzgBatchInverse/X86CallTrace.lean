import Proofs.KzgBatchInverse.X86CallPath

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

variable {c d : Context} {s t : Cpu} {k : Site} {i : Nat}

theorem Cursor.call_public (h : Cursor c i (startPC k) s) (g : Cursor d i (startPC k) t)
    (same : Public c d) :
    callEvents c.adx k s = callEvents d.adx k t ∧ (callEvents c.adx k s).length ≤ 4 := by
  have pc := h.pc.trans (by rw [same.base];exact g.pc.symm : c.base + BitVec.ofNat 64 (startPC k) = t.rip)
  have sp : s.regs.get .rsp = t.regs.get .rsp := by rw [h.stack,g.stack,same.stack]
  have ls := h.live
  have lt := g.live
  rw [callEvents,callEvents,arg_bytes,prepared_stack,prepared_stack,sp,same.adx]
  cases k <;> simp (config := {decide := true}) (disch := simp [ls,lt]) [argCode,parentTrace,
    lea_reg,pc,prepared,ls,lt]
  all_goals repeat first | rfl | constructor

end Crypto.Kzg.BatchInverse.X86_64
