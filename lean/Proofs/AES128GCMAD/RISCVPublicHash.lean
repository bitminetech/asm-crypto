import Proofs.AES128GCMAD.RISCVAuthenticated
import Proofs.AES128CTR.RISCV64PublicFragment

namespace Crypto.AES128GCMAD.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.AES128CTR.RISCV64 (Op observations public_fragment)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.AES128GCMAE.RISCV64 (wrapperStack wrapperInputCount)

theorem SamePublic.workspace {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    wrapperStack a.cpu = wrapperStack b.cpu :=
  congrArg (· - 928#64) (same.registers 2#5 (by decide))

theorem SamePublic.sealedCount {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    wrapperInputCount a.cpu = wrapperInputCount b.cpu := by
  apply BitVec.eq_of_toNat_eq
  rw [input_count a, input_count b, same.inputCount]

theorem SamePublic.associated_address {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    (aadPayload a).base = (aadPayload b).base := by
  simp only [aadPayload, aadBuffer, regionSlice, same.registers 13#5 (by decide), same.aadOffset]

theorem SamePublic.ciphertext_address {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    (ciphertextPayload a).base = (ciphertextPayload b).base := by
  simp only [ciphertextPayload, inputBuffer, regionSlice, same.registers 12#5 (by decide), same.inputOffset]

structure WorkPublic (s t : CPU) : Prop where
  key : s.reg 9#5 = t.reg 9#5
  nonce : s.reg 18#5 = t.reg 18#5
  sealed : s.reg 19#5 = t.reg 19#5
  associated : s.reg 20#5 = t.reg 20#5
  output : s.reg 21#5 = t.reg 21#5
  count : s.reg 22#5 = t.reg 22#5

theorem work_public {base : Addr} {a b : Invocation base} (same : SamePublic a b) {s t : CPU}
    (left : WorkRegisters a s) (right : WorkRegisters b t) : WorkPublic s t := by
  refine ⟨left.arguments.key.trans ((same.registers 10#5 (by decide)).trans right.arguments.key.symm),
    left.arguments.nonce.trans ((same.registers 11#5 (by decide)).trans right.arguments.nonce.symm),
    left.arguments.sealed.trans ((same.registers 12#5 (by decide)).trans right.arguments.sealed.symm),
    left.arguments.associated.trans ((same.registers 13#5 (by decide)).trans right.arguments.associated.symm),
    left.arguments.output.trans ((same.registers 14#5 (by decide)).trans right.arguments.output.symm), ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [left.count, right.count, same.inputCount]

theorem public_zero (s t : CPU) : s.reg 0#5 = t.reg 0#5 :=
  (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm

theorem hash_entry_public {base : Addr} {a b : Invocation base} (same : SamePublic a b) {r q : Crypto.Baseline.Region}
    {resume : Nat} {s t : CPU} (left : PlacedHash a r resume s) (right : PlacedHash b q resume t)
    (pointer : r.base = q.base) (count : r.bytes = q.bytes) :
    hashEvents s = hashEvents t := by
  apply AES128GHASH.RV64.call_trace_public
  refine ⟨left.pc.trans right.pc.symm, ?_⟩
  intro reg member
  simp only [AES128GHASH.RV64.entryPublicRegs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact public_zero s t
  · exact left.link.trans right.link.symm
  · exact left.stack.trans (same.workspace.trans right.stack.symm)
  · exact left.state.trans ((congrArg (· + 768#64) same.workspace).trans right.state.symm)
  · exact left.key.trans ((congrArg (· + 704#64) same.workspace).trans right.key.symm)
  · exact left.input.trans (pointer.trans right.input.symm)
  · exact BitVec.eq_of_toNat_eq (left.count.trans (count.trans right.count.symm))

theorem hash_phase_public {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {r q : Crypto.Baseline.Region} {resume : Nat} {s t u v : CPU} {setupA setupB eventsA eventsB}
    (left : HashPhase a r resume s u setupA eventsA) (right : HashPhase b q resume t v setupB eventsB)
    (pointer : r.base = q.base) (count : r.bytes = q.bytes) (setup : setupA = setupB) :
    eventsA = eventsB := by
  obtain ⟨entryA, foundA, _, traceA⟩ := left.child
  obtain ⟨entryB, foundB, _, traceB⟩ := right.child
  rw [traceA, traceB, setup, hash_entry_public same foundA foundB pointer count]

theorem public_lengths_setup {s t : CPU} (same : PublicFlow [0#5, 2#5, 20#5] s t) :
    lengthsEvents s = lengthsEvents t := by
  have values := public_fragment (ops := lengthValues) (selected := [0#5, 2#5, 7#5]) (by decide +kernel) same
  have left := public_fragment (ops := associatedLengthCode) (selected := [0#5, 2#5, 7#5]) (by decide +kernel) values.2
  have right := public_fragment (ops := ciphertextLengthCode) (selected := [0#5, 2#5, 7#5]) (by decide +kernel) left.2
  have args := public_fragment (ops := lengthArgs) (selected := []) (by decide +kernel) right.2
  unfold lengthsEvents lengthBody
  rw [values.1, left.1, right.1, args.1]

end Crypto.AES128GCMAD.RISCV64
