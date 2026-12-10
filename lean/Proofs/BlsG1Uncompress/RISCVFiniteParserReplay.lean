import Proofs.BlsG1Uncompress.RISCVFiniteReplay
import Proofs.BlsG1Uncompress.RISCVParserBranchCall

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy)

def finitePrepared (s : CPU) : CPU := execute clearFlags (runCopy (execute copySetup s) 6)
def finiteParserSetup (s : CPU) : CPU := execute parserSetup (finitePrepared s)
def finiteParserEntered (base : Addr) (s : CPU) : CPU :=
  {(finiteParserSetup s).put 1#5 (parserResume base) with pc := parserTarget base}

theorem finite_prepared_pc (base : Addr) (s : CPU) (pc : s.pc = base + 0xd6#64)
    (access : FiniteCopyAccess s) : (finitePrepared s).pc = base + 0xfc#64 := by
  have endPC := (finite_copy_positions base s pc access.sourceValid access.destValid access.separate).2.1
  have advance := Crypto.AES128CTR.RISCV64.linear_run_pc clearFlags (runCopy (execute copySetup s) 6) (by decide +kernel)
  simp (config := {decide := true}) [finitePrepared, clearFlags, insn,
    Crypto.AES128CTR.RISCV64.Op.width, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.width, Crypto.ChaCha20.RISCV64.Op.width,
    Crypto.HMACSHA256.RISCV64.Op.width, endPC, BitVec.add_assoc] at advance ⊢
  exact advance

theorem finite_parser_paired {base : Addr} (s t : CPU)
    (pcS : s.pc = base + 0xd6#64) (pcT : t.pc = base + 0xd6#64)
    (imageS : CodeLoadedAt base s) (imageT : CodeLoadedAt base t)
    (entryS : CodeGrants riscvInstructions base s) (entryT : CodeGrants riscvInstructions base t)
    (same : PublicFlow [0#5, 2#5, 9#5, 18#5, 19#5] s t)
    (accessS : FiniteCopyAccess s) (accessT : FiniteCopyAccess t) :
    ∃ events, Replay base s events (finiteParserEntered base s) ∧
      Replay base t events (finiteParserEntered base t) := by
  have small : PublicFlow [0#5, 2#5, 9#5] s t := ⟨same.pc, by
    intro r member
    apply same.regs r
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    rcases member with h | h | h <;> simp [h]⟩
  obtain ⟨a, left, right⟩ := finite_prepare_with_access s t pcS pcT imageS imageT entryS entryT small accessS accessT
  obtain ⟨is, es⟩ := left.keeps_code imageS entryS
  obtain ⟨it, et⟩ := right.keeps_code imageT entryT
  obtain ⟨b, leftSetup, rightSetup, _⟩ := parser_setup_paired (finitePrepared s) (finitePrepared t)
    (finite_prepared_pc base s pcS accessS) (finite_prepared_pc base t pcT accessT)
    (finite_prepared_flow s t same) is it es et
  obtain ⟨is2, es2⟩ := leftSetup.keeps_code is es
  obtain ⟨it2, et2⟩ := rightSetup.keeps_code it et
  have ps : (finiteParserSetup s).pc = base + 0x100#64 := by
    rw [finiteParserSetup, (parser_setup_effect _).pc, finite_prepared_pc base s pcS accessS, BitVec.add_assoc]
    rfl
  have pt : (finiteParserSetup t).pc = base + 0x100#64 := by
    rw [finiteParserSetup, (parser_setup_effect _).pc, finite_prepared_pc base t pcT accessT, BitVec.add_assoc]
    rfl
  obtain ⟨c, leftCall, rightCall⟩ := parser_call_paired (finiteParserSetup s) (finiteParserSetup t) ps pt is2 it2 es2 et2
  exact ⟨a ++ b ++ c, (left.append leftSetup).append leftCall, (right.append rightSetup).append rightCall⟩

end Crypto.BlsG1Uncompress.RISCV64
