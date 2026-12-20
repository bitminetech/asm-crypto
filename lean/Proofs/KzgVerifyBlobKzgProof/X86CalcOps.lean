import Proofs.KzgVerifyBlobKzgProof.X86Calculation
import Proofs.KzgVerifyBlobKzgProof.X86Args

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Wrapper.Follow

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.HMACSHA256.X86_64 (returnCode returnSlots popInstruction restoreSlot restoreEvents
  rangeEvents releaseFrame release_step pop_step)

open Crypto.BlsG1Uncompress.X86_64 (DataGrants)

open Crypto.BlsG1Uncompress.X86_64 (grants_from_events)


open Crypto.Kzg.Challenge.X86_64 (move_q)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.BlsXmd.X86_64 (record record_data)


open Crypto.BlsAggregate.X86_64 (parse_test parseTested)


open Crypto.Poly1305.X86_64 (leaWord lea_word_effect step_add_operand)

def calcOps : Calculation → List Instr
  | .challenge => [leaWord .rcx .r14 131360 7,⟨.mov .q (.reg .rdi) (.reg .rbp),3⟩,
      ⟨.mov .q (.reg .rsi) (.reg .r12),3⟩,leaWord .rdx .r14 138240 7,
      ⟨.mov .q (.mem {base := some .rdx}) (.imm 131240),7⟩]
  | .evaluate => [leaWord .rcx .r14 131392 7,⟨.mov .q (.reg .rsi) (.reg .r14),3⟩,
      leaWord .rdi .r14 131360 7,leaWord .rdx .r14 138240 7,
      ⟨.mov .q (.mem {base := some .rdx}) (.imm 393216),7⟩]

theorem calc_checked (fast : Bool) (c : Calculation) : checkFragment fast (argPC c) (calcOps c) = true := by
  cases fast <;> cases c <;> decide +kernel

#print axioms calc_checked

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Wrapper.Follow
