import Proofs.BlsG2Uncompress.RISCVPolyWalk
import Proofs.BlsG2Uncompress.RISCVSerialPair

set_option maxRecDepth 24000
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun CheckedSailImage)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc restricted_read8 restricted_scope restore_replay)
open Crypto.BlsFpSqrt.RISCV64.Standard (restore_poly restore_power)
open Crypto.BlsFpInverse.RISCV64.Standard (restore_enclosing EnclosingSail native_borrowed_enclosing widen_placement)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)

variable {sc : BorrowScope} {bytes : List (Array UInt8)}


abbrev WrapperImage (base : Addr) (s : CPU) := TextImage riscvInstructions base s

theorem ParserStep.walk (path : ParserStep base high a events b) (code : WrapperImage base s)
    (space : FiniteParserPlacement base s) (st : Stable s a) : Walk a events b := by
  cases path with
  | checked run _ route _ =>
    have head := run.walk space st
    exact head.append (route.walk (code.advance (st.trans head.stable)))

theorem Parsing.walk (path : Parsing base s high events t) (code : WrapperImage base s)
    (space : FiniteParserPlacement base s) : Walk s events t := by
  induction path with
  | first introPath parser _ =>
    exact (introPath.walk code).append (parser.walk code space introPath.stable)
  | second _ setup parser _ before =>
    exact (before.append (setup.walk (code.advance before.stable))).append
      (parser.walk code space (before.stable.trans setup.stable))

theorem SquareStep.walk (path : SquareStep base a events b) (code : WrapperImage base s)
    (room : CurvePlacement base s) (st : Stable s a) : Walk a events b := by
  cases path with
  | run front call =>
    exact (front.walk (code.advance st)).append (square_path_walk call.path (square_image room.square st))

theorem CubeStep.walk (path : CubeStep base a events b) (code : WrapperImage base s)
    (room : CurvePlacement base s) (st : Stable s a) : Walk a events b := by
  cases path with
  | run front call =>
    exact (front.walk (code.advance st)).append (cube_path_walk call.path (cube_image room.cube st))

theorem AddStep.walk (path : AddStep base a events b) (code : WrapperImage base s)
    (room : CurvePlacement base s) (st : Stable s a) : Walk a events b := by
  cases path with
  | run front call =>
    exact (front.walk (code.advance st)).append (add_path_walk call.path (add_image room.add st))

theorem RootStep.walk (path : RootStep base a events b) (code : WrapperImage base a) : Walk a events b := by
  cases path with
  | run introPath call branch =>
    have first := (introPath.walk code).append call.walk
    exact first.append (branch.walk (code.advance first.stable))

theorem ThroughRoot.walk (path : ThroughRoot base s events t) (code : WrapperImage base s)
    (space : FiniteParserPlacement base s) (room : CurvePlacement base s) : Walk s events t := by
  cases path with
  | run parse square cube add root =>
    have p := parse.walk code space
    have q := p.append (square.walk code room p.stable)
    have r := q.append (cube.walk code room q.stable)
    have z := r.append (add.walk code room r.stable)
    exact z.append (root.walk (code.advance z.stable))

theorem SignStep.walk (path : SignStep base a events b) (code : WrapperImage base s)
    (room : SignRoom base s) (st : Stable s a) : Walk a events b := by
  cases path with
  | run front call =>
    exact (front.walk (code.advance st)).append (sign_path_walk call.path room (st.trans front.stable))

theorem FiniteExit.walk (path : FiniteExit base a events b) (code : WrapperImage base s)
    (room : NegPlacement (negEntry base s)) (st : Stable s a) : Walk a events b := by
  cases path with
  | direct exit => exact exit.walk (code.advance st)
  | corrected front neg exit =>
    have p := (front.walk (code.advance st)).append (neg_path_walk neg.path (neg_image room st))
    exact p.append (exit.walk (code.advance (st.trans p.stable)))

theorem Successful.walk (path : Successful base s events t) (code : WrapperImage base (finiteEntry s))
    (space : FiniteParserPlacement base (finiteEntry s)) (room : FiniteLayout base s) :
    Walk (finiteEntry s) events t := by
  cases path with
  | run root sign z copy exit =>
    have p := root.walk code space room.curve
    have q := p.append (sign.walk code room.sign p.stable)
    have r := q.append (z.walk (code.advance q.stable))
    have u := r.append (copy.walk (code.advance r.stable))
    exact u.append (exit.walk code room.negate u.stable)

theorem Entire.walk (path : Entire base s events t) (code : WrapperImage base s)
    (start : SerialStart base s) : Walk s events t := by
  cases path with
  | header p => exact p.walk code
  | malformed init failure =>
    cases failure with
    | failure parsed _ exit =>
      have entry := code.advance init.stable
      have p := parsed.walk entry start.space
      exact (init.walk code).append (p.append (exit.walk (entry.advance p.stable)))
  | nonsquare init failure =>
    cases failure with
    | failure root exit =>
      have entry := code.advance init.stable
      have p := root.walk entry start.space start.layout.curve
      exact (init.walk code).append (p.append (exit.walk (entry.advance p.stable)))
  | success init ok =>
    exact (init.walk code).append (ok.walk (code.advance init.stable) start.space start.layout)

#print axioms ParserStep.walk
#print axioms Parsing.walk
#print axioms SquareStep.walk
#print axioms CubeStep.walk
#print axioms AddStep.walk
#print axioms RootStep.walk
#print axioms ThroughRoot.walk
#print axioms SignStep.walk
#print axioms FiniteExit.walk
#print axioms Successful.walk
#print axioms Entire.walk

end Crypto.BlsG2Uncompress.RISCV64
