import Proofs.BlsPsi2.RISCVPublic

namespace Crypto.BlsPsi2.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fetch_instruction decodeAt decoded_bytes)
open Crypto.Keccak256 (byteLength)

private theorem passive {bytes : List (Array UInt8)}
    (tested : ∀ i : Fin (byteLength bytes + 1), (decodeAt bytes i.val).all
      (fun op => decide (op.registerTarget ≠ some 3 ∧ op.registerTarget ≠ some 4)) = true)
    {off : Nat} {op : Op} (decode : decodeAt bytes off = some op) (r : Reg) (which : r = 3 ∨ r = 4) :
    op.registerTarget ≠ some r := by
  obtain ⟨site⟩ := decoded_bytes decode
  have length := congrArg byteLength site.partition
  have start : off = byteLength site.before := by simpa using site.address
  have enough : off ≤ byteLength bytes := by
    rw [start]
    simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList] at length ⊢
    omega
  have good := tested ⟨off,by omega⟩
  change (decodeAt bytes off).all _ = true at good
  rw [decode] at good
  have eq : op.registerTarget ≠ some 3 ∧ op.registerTarget ≠ some 4 := of_decide_eq_true good
  rcases which with rfl | rfl
  · exact eq.1
  · exact eq.2

private theorem wrapper_static :
    ∀ i : Fin (byteLength riscvInstructions + 1), (decodeAt riscvInstructions i.val).all
      (fun op => decide (op.registerTarget ≠ some 3 ∧ op.registerTarget ≠ some 4)) = true := by decide +kernel

private theorem neg_static (i : Crypto.BlsFp2NegStandard.RISCV64.Image) :
    ∀ off : Fin (byteLength i.bytes + 1), (decodeAt i.bytes off.val).all
      (fun op => decide (op.registerTarget ≠ some 3 ∧ op.registerTarget ≠ some 4)) = true := by
  cases i <;> decide +kernel

private theorem replay_platform {base : Addr} {c : Invocation base} {s t : CPU}
    {events} (i : Image) (walk : Replay i.bytes (i.address c.cpu base) s events t) (ctx : Context c s)
    (tested : ∀ off : Fin (byteLength i.bytes + 1), (decodeAt i.bytes off.val).all
      (fun op => decide (op.registerTarget ≠ some 3 ∧ op.registerTarget ≠ some 4)) = true)
    (r : Reg) (which : r = 3 ∨ r = 4) : t.reg r = s.reg r := by
  induction walk with
  | nil => rfl
  | @step s final op events fetched granted tail ih =>
    have decode := fetch_instruction (ctx.mapped.loaded i) fetched
    have one := op.keeps_register s r (passive tested decode r which)
    have path : Replay i.bytes (i.address c.cpu base) s [op.accesses s] (op.step s) :=
      .step fetched granted (.nil _)
    exact (ih (ctx.advance path)).trans one

theorem wrapper_platform {base : Addr} {c : Invocation base} {s t : CPU} {events}
    (walk : Replay riscvInstructions base s events t) (ctx : Context c s) (r : Reg) (which : r = 3 ∨ r = 4) :
    t.reg r = s.reg r :=
  replay_platform .wrapper walk ctx wrapper_static r which

theorem neg_platform {base : Addr} {c : Invocation base} {initial s t : CPU} {events}
    (e : NegEntry c initial s) (walk : Crypto.BlsFp2NegStandard.RISCV64.Path s s events t) (r : Reg) (which : r = 3 ∨ r = 4) :
    t.reg r = s.reg r := by
  suffices h : ∀ {cur out} {tr}, Crypto.BlsFp2NegStandard.RISCV64.Path s cur tr out → Context c cur → out.reg r = cur.reg r from
    h walk e.ctx
  intro cur out tr path ctx
  induction path with
  | nil => rfl
  | segment i lead _ ih =>
    have addr := neg_image_address (origin := c.cpu) e.pc i
    rw [addr] at lead
    exact (ih (ctx.advance lead)).trans (replay_platform (.negate i) lead ctx (neg_static i) r which)

end Crypto.BlsPsi2.RISCV64
