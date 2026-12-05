import Proofs.BlsFp2Mul.ARMTraceCertificates.Group0
import Proofs.BlsFp2Mul.ARMTraceCertificates.Group1
import Proofs.BlsFp2Mul.ARMTraceCertificates.Group2
import Proofs.BlsFp2Mul.ARMTraceCertificates.Group3
import Proofs.BlsFp2Mul.ARMTraceCertificates.Group4
import Proofs.BlsFp2Mul.ARMTraceCertificates.Group5

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 20000000 in
theorem code_fragments : code =
    fragment 0 ++
      fragment 1 ++
      fragment 2 ++
      fragment 3 ++
      fragment 4 ++
      fragment 5 ++
      fragment 6 ++
      fragment 7 ++
      fragment 8 ++
      fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29 := by
  decide +kernel

set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
attribute [local irreducible] fragment heldAt

private theorem image_tail_28 : checkStraightLine image 4480
    (fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_28.2.2.2.1 fragment_28.2.1
  rw [fragment_28.2.2.2.2]
  exact fragment_29.2

private theorem image_tail_27 : checkStraightLine image 4320
    (fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_27.2.2.2.1 fragment_27.2.1
  rw [fragment_27.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_28

private theorem image_tail_26 : checkStraightLine image 4160
    (fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_26.2.2.2.1 fragment_26.2.1
  rw [fragment_26.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_27

private theorem image_tail_25 : checkStraightLine image 4000
    (fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_25.2.2.2.1 fragment_25.2.1
  rw [fragment_25.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_26

private theorem image_tail_24 : checkStraightLine image 3840
    (fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_24.2.2.2.1 fragment_24.2.1
  rw [fragment_24.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_25

private theorem image_tail_23 : checkStraightLine image 3680
    (fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_23.2.2.2.1 fragment_23.2.1
  rw [fragment_23.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_24

private theorem image_tail_22 : checkStraightLine image 3520
    (fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_22.2.2.2.1 fragment_22.2.1
  rw [fragment_22.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_23

private theorem image_tail_21 : checkStraightLine image 3360
    (fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_21.2.2.2.1 fragment_21.2.1
  rw [fragment_21.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_22

private theorem image_tail_20 : checkStraightLine image 3200
    (fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_20.2.2.2.1 fragment_20.2.1
  rw [fragment_20.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_21

private theorem image_tail_19 : checkStraightLine image 3040
    (fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_19.2.2.2.1 fragment_19.2.1
  rw [fragment_19.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_20

private theorem image_tail_18 : checkStraightLine image 2880
    (fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_18.2.2.2.1 fragment_18.2.1
  rw [fragment_18.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_19

private theorem image_tail_17 : checkStraightLine image 2720
    (fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_17.2.2.2.1 fragment_17.2.1
  rw [fragment_17.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_18

private theorem image_tail_16 : checkStraightLine image 2560
    (fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_16.2.2.2.1 fragment_16.2.1
  rw [fragment_16.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_17

private theorem image_tail_15 : checkStraightLine image 2400
    (fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_15.2.2.2.1 fragment_15.2.1
  rw [fragment_15.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_16

private theorem image_tail_14 : checkStraightLine image 2240
    (fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_14.2.2.2.1 fragment_14.2.1
  rw [fragment_14.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_15

private theorem image_tail_13 : checkStraightLine image 2080
    (fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_13.2.2.2.1 fragment_13.2.1
  rw [fragment_13.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_14

private theorem image_tail_12 : checkStraightLine image 1920
    (fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_12.2.2.2.1 fragment_12.2.1
  rw [fragment_12.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_13

private theorem image_tail_11 : checkStraightLine image 1760
    (fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_11.2.2.2.1 fragment_11.2.1
  rw [fragment_11.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_12

private theorem image_tail_10 : checkStraightLine image 1600
    (fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_10.2.2.2.1 fragment_10.2.1
  rw [fragment_10.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_11

private theorem image_tail_9 : checkStraightLine image 1440
    (fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_9.2.2.2.1 fragment_9.2.1
  rw [fragment_9.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_10

private theorem image_tail_8 : checkStraightLine image 1280
    (fragment 8 ++
      fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_8.2.2.2.1 fragment_8.2.1
  rw [fragment_8.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_9

private theorem image_tail_7 : checkStraightLine image 1120
    (fragment 7 ++
      fragment 8 ++
      fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_7.2.2.2.1 fragment_7.2.1
  rw [fragment_7.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_8

private theorem image_tail_6 : checkStraightLine image 960
    (fragment 6 ++
      fragment 7 ++
      fragment 8 ++
      fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_6.2.2.2.1 fragment_6.2.1
  rw [fragment_6.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_7

private theorem image_tail_5 : checkStraightLine image 800
    (fragment 5 ++
      fragment 6 ++
      fragment 7 ++
      fragment 8 ++
      fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_5.2.2.2.1 fragment_5.2.1
  rw [fragment_5.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_6

private theorem image_tail_4 : checkStraightLine image 640
    (fragment 4 ++
      fragment 5 ++
      fragment 6 ++
      fragment 7 ++
      fragment 8 ++
      fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_4.2.2.2.1 fragment_4.2.1
  rw [fragment_4.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_5

private theorem image_tail_3 : checkStraightLine image 480
    (fragment 3 ++
      fragment 4 ++
      fragment 5 ++
      fragment 6 ++
      fragment 7 ++
      fragment 8 ++
      fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_3.2.2.2.1 fragment_3.2.1
  rw [fragment_3.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_4

private theorem image_tail_2 : checkStraightLine image 320
    (fragment 2 ++
      fragment 3 ++
      fragment 4 ++
      fragment 5 ++
      fragment 6 ++
      fragment 7 ++
      fragment 8 ++
      fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_2.2.2.2.1 fragment_2.2.1
  rw [fragment_2.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_3

private theorem image_tail_1 : checkStraightLine image 160
    (fragment 1 ++
      fragment 2 ++
      fragment 3 ++
      fragment 4 ++
      fragment 5 ++
      fragment 6 ++
      fragment 7 ++
      fragment 8 ++
      fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_1.2.2.2.1 fragment_1.2.1
  rw [fragment_1.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_2

private theorem image_tail_0 : checkStraightLine image 0
    (fragment 0 ++
      fragment 1 ++
      fragment 2 ++
      fragment 3 ++
      fragment 4 ++
      fragment 5 ++
      fragment 6 ++
      fragment 7 ++
      fragment 8 ++
      fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  apply image_append _ _ _ fragment_0.2.2.2.1 fragment_0.2.1
  rw [fragment_0.2.2.2.2]
  simpa only [List.append_assoc] using image_tail_1

private theorem public_tail_28 : checkPublic (heldAt 28)
    (fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_28.1, fragment_28.2.2.1]
  exact fragment_29.1

private theorem public_tail_27 : checkPublic (heldAt 27)
    (fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_27.1, fragment_27.2.2.1]
  simpa only [List.append_assoc] using public_tail_28

private theorem public_tail_26 : checkPublic (heldAt 26)
    (fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_26.1, fragment_26.2.2.1]
  simpa only [List.append_assoc] using public_tail_27

private theorem public_tail_25 : checkPublic (heldAt 25)
    (fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_25.1, fragment_25.2.2.1]
  simpa only [List.append_assoc] using public_tail_26

private theorem public_tail_24 : checkPublic (heldAt 24)
    (fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_24.1, fragment_24.2.2.1]
  simpa only [List.append_assoc] using public_tail_25

private theorem public_tail_23 : checkPublic (heldAt 23)
    (fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_23.1, fragment_23.2.2.1]
  simpa only [List.append_assoc] using public_tail_24

private theorem public_tail_22 : checkPublic (heldAt 22)
    (fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_22.1, fragment_22.2.2.1]
  simpa only [List.append_assoc] using public_tail_23

private theorem public_tail_21 : checkPublic (heldAt 21)
    (fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_21.1, fragment_21.2.2.1]
  simpa only [List.append_assoc] using public_tail_22

private theorem public_tail_20 : checkPublic (heldAt 20)
    (fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_20.1, fragment_20.2.2.1]
  simpa only [List.append_assoc] using public_tail_21

private theorem public_tail_19 : checkPublic (heldAt 19)
    (fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_19.1, fragment_19.2.2.1]
  simpa only [List.append_assoc] using public_tail_20

private theorem public_tail_18 : checkPublic (heldAt 18)
    (fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_18.1, fragment_18.2.2.1]
  simpa only [List.append_assoc] using public_tail_19

private theorem public_tail_17 : checkPublic (heldAt 17)
    (fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_17.1, fragment_17.2.2.1]
  simpa only [List.append_assoc] using public_tail_18

private theorem public_tail_16 : checkPublic (heldAt 16)
    (fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_16.1, fragment_16.2.2.1]
  simpa only [List.append_assoc] using public_tail_17

private theorem public_tail_15 : checkPublic (heldAt 15)
    (fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_15.1, fragment_15.2.2.1]
  simpa only [List.append_assoc] using public_tail_16

private theorem public_tail_14 : checkPublic (heldAt 14)
    (fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_14.1, fragment_14.2.2.1]
  simpa only [List.append_assoc] using public_tail_15

private theorem public_tail_13 : checkPublic (heldAt 13)
    (fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_13.1, fragment_13.2.2.1]
  simpa only [List.append_assoc] using public_tail_14

private theorem public_tail_12 : checkPublic (heldAt 12)
    (fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_12.1, fragment_12.2.2.1]
  simpa only [List.append_assoc] using public_tail_13

private theorem public_tail_11 : checkPublic (heldAt 11)
    (fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_11.1, fragment_11.2.2.1]
  simpa only [List.append_assoc] using public_tail_12

private theorem public_tail_10 : checkPublic (heldAt 10)
    (fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_10.1, fragment_10.2.2.1]
  simpa only [List.append_assoc] using public_tail_11

private theorem public_tail_9 : checkPublic (heldAt 9)
    (fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_9.1, fragment_9.2.2.1]
  simpa only [List.append_assoc] using public_tail_10

private theorem public_tail_8 : checkPublic (heldAt 8)
    (fragment 8 ++
      fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_8.1, fragment_8.2.2.1]
  simpa only [List.append_assoc] using public_tail_9

private theorem public_tail_7 : checkPublic (heldAt 7)
    (fragment 7 ++
      fragment 8 ++
      fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_7.1, fragment_7.2.2.1]
  simpa only [List.append_assoc] using public_tail_8

private theorem public_tail_6 : checkPublic (heldAt 6)
    (fragment 6 ++
      fragment 7 ++
      fragment 8 ++
      fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_6.1, fragment_6.2.2.1]
  simpa only [List.append_assoc] using public_tail_7

private theorem public_tail_5 : checkPublic (heldAt 5)
    (fragment 5 ++
      fragment 6 ++
      fragment 7 ++
      fragment 8 ++
      fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_5.1, fragment_5.2.2.1]
  simpa only [List.append_assoc] using public_tail_6

private theorem public_tail_4 : checkPublic (heldAt 4)
    (fragment 4 ++
      fragment 5 ++
      fragment 6 ++
      fragment 7 ++
      fragment 8 ++
      fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_4.1, fragment_4.2.2.1]
  simpa only [List.append_assoc] using public_tail_5

private theorem public_tail_3 : checkPublic (heldAt 3)
    (fragment 3 ++
      fragment 4 ++
      fragment 5 ++
      fragment 6 ++
      fragment 7 ++
      fragment 8 ++
      fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_3.1, fragment_3.2.2.1]
  simpa only [List.append_assoc] using public_tail_4

private theorem public_tail_2 : checkPublic (heldAt 2)
    (fragment 2 ++
      fragment 3 ++
      fragment 4 ++
      fragment 5 ++
      fragment 6 ++
      fragment 7 ++
      fragment 8 ++
      fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_2.1, fragment_2.2.2.1]
  simpa only [List.append_assoc] using public_tail_3

private theorem public_tail_1 : checkPublic (heldAt 1)
    (fragment 1 ++
      fragment 2 ++
      fragment 3 ++
      fragment 4 ++
      fragment 5 ++
      fragment 6 ++
      fragment 7 ++
      fragment 8 ++
      fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_1.1, fragment_1.2.2.1]
  simpa only [List.append_assoc] using public_tail_2

private theorem public_tail_0 : checkPublic (heldAt 0)
    (fragment 0 ++
      fragment 1 ++
      fragment 2 ++
      fragment 3 ++
      fragment 4 ++
      fragment 5 ++
      fragment 6 ++
      fragment 7 ++
      fragment 8 ++
      fragment 9 ++
      fragment 10 ++
      fragment 11 ++
      fragment 12 ++
      fragment 13 ++
      fragment 14 ++
      fragment 15 ++
      fragment 16 ++
      fragment 17 ++
      fragment 18 ++
      fragment 19 ++
      fragment 20 ++
      fragment 21 ++
      fragment 22 ++
      fragment 23 ++
      fragment 24 ++
      fragment 25 ++
      fragment 26 ++
      fragment 27 ++
      fragment 28 ++
      fragment 29) = true := by
  try simp only [List.append_assoc]
  rw [check_append, fragment_0.1, fragment_0.2.2.1]
  simpa only [List.append_assoc] using public_tail_1

theorem image_decodes : checkStraightLine image 0 code = true := by
  rw [code_fragments]
  simpa only [List.append_assoc] using image_tail_0

theorem public_trace {base : BitVec 64} {s t outS outT : Arm64.State}
    {eventsS eventsT : List InstructionObservation}
    (walkS : Replay (image base) s code eventsS outS)
    (walkT : Replay (image base) t code eventsT outT)
    (same : Crypto.AES128CTR.ARM64.PublicRegisters publicEntry s t) : eventsS = eventsT := by
  apply trace_checked walkS walkT same
  rw [code_fragments]
  simpa only [List.append_assoc, heldAt, if_pos rfl] using public_tail_0

end Crypto.BlsFp2Mul.ARM64
