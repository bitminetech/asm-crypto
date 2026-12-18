import Proofs.BlsXmd.X86Program

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsXmd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses copyByte rangeEvents)
open Crypto.Keccak256 (byteLength)

open Crypto.Poly1305.X86_64 (callerEnter)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.X86_64 (linear)
open Crypto.Poly1305.X86_64 (scalarShape)

private def checked (part : Section) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (off < 2 ^ 64 ∧ instructionAt part off = some i) &&
      (scalarShape i.op).isSome && (tail.isEmpty || linear i) &&
      checked part (off + i.len) tail

private theorem check_eq (part : Section) (off : Nat) (ops : List Instr) :
    checkSequence part off ops = checked part off ops := by
  induction ops generalizing off with
  | nil => rfl
  | cons i rest ih => rw [checkSequence, checked, decode_at_eq, ih]

theorem checked_enterWorker_0 (image : Image) :
    checkSequence (.worker image) 0 enterWorker = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_capture_14 (image : Image) :
    checkSequence (.worker image) 14 capture = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_initOutput_28 (image : Image) :
    checkSequence (.worker image) 28 initOutput = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_readTag_40 (image : Image) :
    checkSequence (.worker image) 40 readTag = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_compareTag_51 (image : Image) :
    checkSequence (.worker image) 51 compareTag = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_loadPrefix_60 (image : Image) :
    checkSequence (.worker image) 60 loadPrefix = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_copyByte_79 (image : Image) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks (.worker image)) 79 = some copyByte := by
  rw [decode_at_eq]; cases image <;> decide +kernel

theorem checked_longArgs_81 (image : Image) :
    checkSequence (.worker image) 81 longArgs = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_copyByte_87 (image : Image) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks (.worker image)) 87 = some copyByte := by
  rw [decode_at_eq]; cases image <;> decide +kernel

theorem checked_oversizeLength_89 (image : Image) :
    checkSequence (.worker image) 89 oversizeLength = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_packet_93 (image : Image) :
    checkSequence (.worker image) 93 packet = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_longDest_119 (image : Image) :
    checkSequence (.worker image) 119 longDest = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_shaCall_123 (image : Image) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks (.worker image)) 123 = some (shaCall image 128) := by
  rw [decode_at_eq]; cases image <;> decide +kernel

theorem checked_longDone_128 (image : Image) :
    checkSequence (.worker image) 128 longDone = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_shortArgs_136 (image : Image) :
    checkSequence (.worker image) 136 shortArgs = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_copyByte_146 (image : Image) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks (.worker image)) 146 = some copyByte := by
  rw [decode_at_eq]; cases image <;> decide +kernel

theorem checked_sealTag_148 (image : Image) :
    checkSequence (.worker image) 148 sealTag = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_zeroArgs_160 (image : Image) :
    checkSequence (.worker image) 160 zeroArgs = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_zeroPad_169 (image : Image) :
    checkSequence (.worker image) 169 zeroPad = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_messageArgs_225 (image : Image) :
    checkSequence (.worker image) 225 messageArgs = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_copyByte_239 (image : Image) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks (.worker image)) 239 = some copyByte := by
  rw [decode_at_eq]; cases image <;> decide +kernel

theorem checked_putLength_241 (image : Image) :
    checkSequence (.worker image) 241 putLength = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_suffixArgs_261 (image : Image) :
    checkSequence (.worker image) 261 suffixArgs = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_copyByte_268 (image : Image) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks (.worker image)) 268 = some copyByte := by
  rw [decode_at_eq]; cases image <;> decide +kernel

theorem checked_measured_270 (image : Image) :
    checkSequence (.worker image) 270 measured = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_packet_283 (image : Image) :
    checkSequence (.worker image) 283 packet = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_seedDest_309 (image : Image) :
    checkSequence (.worker image) 309 seedDest = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_shaCall_313 (image : Image) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks (.worker image)) 313 = some (shaCall image 318) := by
  rw [decode_at_eq]; cases image <;> decide +kernel

theorem checked_seedArgs_318 (image : Image) :
    checkSequence (.worker image) 318 seedArgs = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_moveSeed_329 (image : Image) :
    checkSequence (.worker image) 329 moveSeed = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_counters_385 (image : Image) :
    checkSequence (.worker image) 385 counters = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_putIndex_402 (image : Image) :
    checkSequence (.worker image) 402 putIndex = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_suffixArgs_419 (image : Image) :
    checkSequence (.worker image) 419 suffixArgs = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_copyByte_426 (image : Image) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks (.worker image)) 426 = some copyByte := by
  rw [decode_at_eq]; cases image <;> decide +kernel

theorem checked_measured_428 (image : Image) :
    checkSequence (.worker image) 428 measured = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_packet_441 (image : Image) :
    checkSequence (.worker image) 441 packet = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_roundDest_467 (image : Image) :
    checkSequence (.worker image) 467 roundDest = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_shaCall_471 (image : Image) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks (.worker image)) 471 = some (shaCall image 476) := by
  rw [decode_at_eq]; cases image <;> decide +kernel

theorem checked_remaining_476 (image : Image) :
    checkSequence (.worker image) 476 remaining = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_selectCount_492 (image : Image) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks (.worker image)) 492 = some selectCount := by
  rw [decode_at_eq]; cases image <;> decide +kernel

theorem checked_outputArgs_496 (image : Image) :
    checkSequence (.worker image) 496 outputArgs = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_copyByte_513 (image : Image) :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks (.worker image)) 513 = some copyByte := by
  rw [decode_at_eq]; cases image <;> decide +kernel

theorem checked_finished_515 (image : Image) :
    checkSequence (.worker image) 515 finished = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_increase_522 (image : Image) :
    checkSequence (.worker image) 522 increase = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_mixWords_527 (image : Image) :
    checkSequence (.worker image) 527 mixWords = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_again_587 (image : Image) :
    checkSequence (.worker image) 587 again = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_success_592 (image : Image) :
    checkSequence (.worker image) 592 success = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_exitWorker_597 (image : Image) :
    checkSequence (.worker image) 597 exitWorker = true := by
  rw [check_eq]; cases image <;> decide +kernel

theorem checked_enterOuter_0 :
    checkSequence .wrapper 0 enterOuter = true := by
  rw [check_eq]; decide +kernel

theorem checked_checkLength_14 :
    checkSequence .wrapper 14 checkLength = true := by
  rw [check_eq]; decide +kernel

theorem checked_checkInputs_26 :
    checkSequence .wrapper 26 checkInputs = true := by
  rw [check_eq]; decide +kernel

theorem checked_checkFixed_36 :
    checkSequence .wrapper 36 checkFixed = true := by
  rw [check_eq]; decide +kernel

theorem checked_checkWork_44 :
    checkSequence .wrapper 44 checkWork = true := by
  rw [check_eq]; decide +kernel

theorem checked_checkUniform_49 :
    checkSequence .wrapper 49 checkUniform = true := by
  rw [check_eq]; decide +kernel

theorem checked_jumpWorker_58 :
    Crypto.X86_64.FieldReplay.decodeAt decodeChunk (chunks .wrapper) 58 = some jumpWorker := by
  rw [decode_at_eq]; decide +kernel

theorem checked_exitOuter_63 :
    checkSequence .wrapper 63 exitOuter = true := by
  rw [check_eq]; decide +kernel

theorem checked_badLength_78 :
    checkSequence .wrapper 78 badLength = true := by
  rw [check_eq]; decide +kernel

theorem checked_exitOuter_83 :
    checkSequence .wrapper 83 exitOuter = true := by
  rw [check_eq]; decide +kernel

theorem checked_noSpace_98 :
    checkSequence .wrapper 98 noSpace = true := by
  rw [check_eq]; decide +kernel

theorem checked_exitOuter_103 :
    checkSequence .wrapper 103 exitOuter = true := by
  rw [check_eq]; decide +kernel

#print axioms checked_enterWorker_0
#print axioms checked_capture_14
#print axioms checked_initOutput_28
#print axioms checked_readTag_40
#print axioms checked_compareTag_51
#print axioms checked_loadPrefix_60
#print axioms checked_copyByte_79
#print axioms checked_longArgs_81
#print axioms checked_copyByte_87
#print axioms checked_oversizeLength_89
#print axioms checked_packet_93
#print axioms checked_longDest_119
#print axioms checked_shaCall_123
#print axioms checked_longDone_128
#print axioms checked_shortArgs_136
#print axioms checked_copyByte_146
#print axioms checked_sealTag_148
#print axioms checked_zeroArgs_160
#print axioms checked_zeroPad_169
#print axioms checked_messageArgs_225
#print axioms checked_copyByte_239
#print axioms checked_putLength_241
#print axioms checked_suffixArgs_261
#print axioms checked_copyByte_268
#print axioms checked_measured_270
#print axioms checked_packet_283
#print axioms checked_seedDest_309
#print axioms checked_shaCall_313
#print axioms checked_seedArgs_318
#print axioms checked_moveSeed_329
#print axioms checked_counters_385
#print axioms checked_putIndex_402
#print axioms checked_suffixArgs_419
#print axioms checked_copyByte_426
#print axioms checked_measured_428
#print axioms checked_packet_441
#print axioms checked_roundDest_467
#print axioms checked_shaCall_471
#print axioms checked_remaining_476
#print axioms checked_selectCount_492
#print axioms checked_outputArgs_496
#print axioms checked_copyByte_513
#print axioms checked_finished_515
#print axioms checked_increase_522
#print axioms checked_mixWords_527
#print axioms checked_again_587
#print axioms checked_success_592
#print axioms checked_exitWorker_597
#print axioms checked_enterOuter_0
#print axioms checked_checkLength_14
#print axioms checked_checkInputs_26
#print axioms checked_checkFixed_36
#print axioms checked_checkWork_44
#print axioms checked_checkUniform_49
#print axioms checked_jumpWorker_58
#print axioms checked_exitOuter_63
#print axioms checked_badLength_78
#print axioms checked_exitOuter_83
#print axioms checked_noSpace_98
#print axioms checked_exitOuter_103

end Crypto.BlsXmd.X86_64
