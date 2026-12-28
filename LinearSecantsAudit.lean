import FunctionFieldLRC.LinearSecants

/-! # Project-wide axiom audit and selected public statements -/

open FunctionFieldLRC FunctionFieldLRC.Quadratic

open Lean in
set_option maxHeartbeats 2000000 in
-- Inspect the transitive axiom dependencies of the entire local import closure.
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut count : Nat := 0
  let mut thms : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`FunctionFieldLRC).isPrefixOf mod then
      modules := modules + 1
      for c in data.constants do
        count := count + 1
        if c.isTheorem then thms := thms + 1
        let deps ← collectAxioms c.name
        for ax in deps do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Unexpected dependency {ax} in {c.name}"
  if thms == 0 then throwError "No project theorems found"
  logInfo m!"Passed. Audited {count} declarations including {thms} theorem declarations across {modules} project modules."


#check NormCover
#check QuadraticThreshold
#check capture
#check seed_of_norm_cover
#check thin_blocks
#check lower_of_free_outside
#check many_overlaps
#print axioms normCover_iff_exists_isCoveringFamily
#print axioms coveringNumber_one
#print axioms lower_of_shifts
#print axioms lower_of_frequent_powers
#print axioms Transition.deletion_budget
#print axioms Track.run_bound
#print axioms capture
#print axioms seed_of_norm_cover
#print axioms ShiftDecomposition.decomposition_tuple
#print axioms thin_blocks
#print axioms BlockIntersection.nonfree_law
#print axioms Association.Law.miss_of_maxima
#print axioms exists_large_eval_set
#print axioms lower_of_free_outside
#print axioms many_overlaps
#print axioms lower_of_section_five
#print axioms quadratic_iff_no_obstruction
#print axioms many_partial_overlaps
#print axioms counterexample_cases
#print axioms quadratic_iff_no_remaining
#check Numerator.diagonal_estimate
#print axioms Numerator.group_count
#print axioms Numerator.exponent_sum
#print axioms Numerator.Group.probability
#print axioms Numerator.diagonal_estimate

open FunctionFieldLRC.Quadratic.LinearRange

#check conditional_moments
#check second_moment
#check outer_gap_real
#check simultaneous_moments
#check uniform_mean_square
#check near_second_moment
#check window_small
#check divisor_dichotomy
#check near_divisor_dichotomy
#check frequent_common_multiple
#check remove_frequent
#check NearCover.remove_frequent
#print ReducedFamily
#print NearCover
#print axioms conditional_moments
#print axioms second_moment
#print axioms outer_gap_real
#print axioms simultaneous_moments
#print axioms uniform_mean_square
#print axioms near_second_moment
#print axioms window_small
#print axioms divisor_dichotomy
#print axioms near_divisor_dichotomy
#print axioms frequent_common_multiple
#print axioms remove_frequent
#print axioms NearCover.remove_frequent
#print axioms first_hit
#print axioms joint_independent
#print axioms interlock
#print axioms extension_union
#print axioms badMass_row
#print axioms edge_count
#print axioms Gap.product
#print axioms Z_eq_one_of_miss
#print axioms near_moments
#print axioms near_outer_gap
#print axioms NearGap.product
#print axioms scale_multiplicity
#print axioms scale_totalExcess
#print axioms NearCover.miss
#print axioms exists_divided_fibre

#print WideSeed
#print RareCore
#check wide_capture
#check wide_seed
#check wide_seed_explicit
#check norm_cover_seed
#check lower_of_spread
#check linear_iff_no_sublinear_counterexamples
#check one_over_50000_iff
#check linear_iff_no_wide_obstruction
#print axioms wide_capture
#print axioms wide_seed
#print axioms wide_seed_explicit
#print axioms norm_cover_seed
#print axioms lower_of_spread
#print axioms linear_iff_no_sublinear_counterexamples
#print axioms one_over_50000_iff
#print axioms linear_iff_no_wide_obstruction
#print axioms thinP_valid
#print axioms thinP_slope
#print axioms loss_per_output
#print axioms thin_walk
#print axioms scaled_wide_triple
#print axioms wide_path_mass
#print axioms wide_enlarge
#print axioms rare_core
#print axioms linear_iff_real_slope

#print Preserves
#print NearCover
#print RegularModel
#print DenseCore
#print CompressedObstruction
#check linear_window_capture
#check second_model
#check cubic_model
#check almost_q_intersections
#check near_full_partial_count
#check lower_of_missing_core
#check compress_obstruction
#check equality_iff_no_compressed_obstruction
#check linear_iff_no_compressed_obstruction
#print axioms rational_window
#print axioms positive_small
#print axioms neighbour_lower
#print axioms neighbour_upper
#print axioms block_transport
#print axioms packed_model
#print axioms seed_model
#print axioms coarse_model
#print axioms Model.regularize
#print axioms Preserves.lift_excluded
#print axioms Preserves.rank_le
#print axioms prime_incidence
#print axioms weight_mean
#print axioms weight_tail
#print axioms RegularModel.trim
#print axioms weight_product
#print axioms sum_divisors_le_euler
#print axioms degree_fibre_bound
#print axioms slope_euler
#print axioms thinP_weighted_row
#print axioms trim_walk
#print axioms trim_slope
#print axioms weighted_path_mass
#print axioms weighted_gap
#print axioms linear_window_capture
#print axioms second_model
#print axioms cubic_model
#print axioms almost_q_intersections
#print axioms near_full_partial_count
#print axioms lower_of_missing_core
#print axioms compress_obstruction
#print axioms equality_iff_no_compressed_obstruction
#print axioms linear_iff_no_compressed_obstruction

#print ModelBad
#check sharp_model
#check quadratic_model
#check quadratic_partial_count
#check model_bad_at_every_scale
#check ratio_degree_zero
#check linear_iff_no_quadratic_model_sequence
#print axioms cheap_pair_survives
#print axioms many_cheap
#print axioms cheap_isolated
#print axioms cheap_core
#print axioms mixed_lower
#print axioms mixed_pointwise
#print axioms primeWitness_mem_mul
#print axioms primeWitness_notMem
#print axioms prime_union
#print axioms mixed_gate
#print axioms mixed_budget
#print axioms label_divisor
#print axioms label_gap
#print axioms label_clearing
#print axioms label_primitive_image
#print axioms sharp_window
#print axioms single_window
#print axioms sharp_model
#print axioms quadratic_model
#print axioms quadratic_partial_count
#print axioms model_bad_at_every_scale
#print axioms ratio_degree_zero
#print axioms linear_iff_no_quadratic_model_sequence

#print Screened
#print DescentData
#print DescentStep
#check principal_projection
#check lower_of_dense_ball
#check sparse_ball
#check quadratic_frequency
#check screened_of_regular
#check exists_minimum_data
#check real_slope_of_descent
#print axioms project_compatible
#print axioms project_single_eq
#print axioms project_miss_bound
#print axioms project_collisions
#print axioms project_good_set
#print axioms lit_compatible
#print axioms project_point
#print axioms project_mass
#print axioms project_arithmetic
#print axioms project_degree
#print axioms strict_small_singletons
#print axioms Preserves.pull_ball
#print axioms Preserves.sparse_ball
#print axioms regular_degree_gt
#print axioms project_blocking
#print axioms project_blocking_add
#print axioms sieve_avg
#print axioms sieve_separation
#print axioms frequency_count
#print axioms frequency_primes
#print axioms clean_cov_quadratic
#print axioms sieve_quadratic
#print axioms sieve_variance
#print axioms frequency_trim
#print axioms frequencyMap_count
#print axioms frequency_transfer
#print axioms joint_budget
#print axioms frequency_concentration
#print axioms frequency_sharp
#print axioms frequency_pairs
#print axioms frequency_edges
#print axioms frequency_core
#print axioms many_clean_edges
#print axioms minimal_regular
#print axioms descent_arithmetic
#print axioms linear_of_descent
#print axioms principal_projection
#print axioms lower_of_dense_ball
#print axioms sparse_ball
#print axioms quadratic_frequency
#print axioms screened_of_regular
#print axioms exists_minimum_data
#print axioms real_slope_of_descent

#check uniform_secants
#print axioms uniform_secants
#check secant_bad
#print axioms secant_bad
#check star_close
#print axioms star_close
#check secant_block
#print axioms secant_block
#check short_lines
#print axioms short_lines
#check short_lines_any
#print axioms short_lines_any
#check short_lines_epsilon
#print axioms short_lines_epsilon
#check screened_short
#print axioms screened_short
#check mark_energy
#print axioms mark_energy
#check rough_gauss
#print axioms rough_gauss
#check rough_prime_error
#print axioms rough_prime_error
#check kakeya_box
#print axioms kakeya_box
#check kakeya_lift
#print axioms kakeya_lift
#check kakeya_rich
#print axioms kakeya_rich
#check kakeya_weighted
#print axioms kakeya_weighted
#check mark_cell
#print axioms mark_cell
#check mark_slope
#print axioms mark_slope
#check mark_density
#print axioms mark_density
#check descent_weighted
#print axioms descent_weighted
#check descent_lift
#print axioms descent_lift
#check descent_cost
#print axioms descent_cost
#check Kernel.scale_lt
#print axioms Kernel.scale_lt
#check descent_of_kernel
#print axioms descent_of_kernel
#check kernel_of_marks
#print axioms kernel_of_marks
#check kernel_step_of_marking
#print axioms kernel_step_of_marking
#check slope_of_marking
#print axioms slope_of_marking
#check rough_recurrence
#print axioms rough_recurrence
#check roughLayer_card_bounds
#print axioms roughLayer_card_bounds
#check cleanLayer_large
#print axioms cleanLayer_large
#check rough_rank
#print axioms rough_rank
#check rough_space_card
#print axioms rough_space_card
#check mark_space
#print axioms mark_space
#check numerator_count
#print axioms numerator_count
#check mark_separated
#print axioms mark_separated
#check mark_shape
#print axioms mark_shape
#check mark_center_shape
#print axioms mark_center_shape
#check mark_count_low
#print axioms mark_count_low
#check mark_orient_cost
#print axioms mark_orient_cost
#check mark_union
#print axioms mark_union
#check mark_typical
#print axioms mark_typical
#check mark_single
#print axioms mark_single
#check mark_joint_unrelated
#print axioms mark_joint_unrelated
#check mark_waste_sum
#print axioms mark_waste_sum
#check marking_of_small
#print axioms marking_of_small
#check slope_of_small
#print axioms slope_of_small
#check degree_barrier
#print axioms degree_barrier
#check quadratic_bound
#print axioms quadratic_bound
#check quadratic_threshold
#print axioms quadratic_threshold
#check mark_large
#print axioms mark_large
#check mark_cubic_poly
#print axioms mark_cubic_poly
#check mark_fiber_cubic
#print axioms mark_fiber_cubic
#check mark_allocation_two
#print axioms mark_allocation_two
#check mark_label_orient
#print axioms mark_label_orient
#check labelType_card
#print axioms labelType_card
#check mark_decay
#print axioms mark_decay
#check large_label_bound
#print axioms large_label_bound
#check uniform_label_bound
#print axioms uniform_label_bound
#check smallSum_of_budget
#print axioms smallSum_of_budget
#check small_relations
#print axioms small_relations
#check uniform_descent
#print axioms uniform_descent
#check fracNorm_lt_iff
#print axioms fracNorm_lt_iff
#check normCover_iff_exists_isCoveringFamily
#print axioms normCover_iff_exists_isCoveringFamily
#check coveringNumber_attained
#print axioms coveringNumber_attained
#check coveringNumber_le_card
#print axioms coveringNumber_le_card
#check coveringNumber_eq_iff
#print axioms coveringNumber_eq_iff
#check linear_iff_real_slope
#print axioms linear_iff_real_slope
#check explicitSlope_pos
#print axioms explicitSlope_pos
#check exact_linear_bound
#print axioms exact_linear_bound
#check exact_linear_slope
#print axioms exact_linear_slope
#check sharp_laurent_threshold
#print axioms sharp_laurent_threshold
#check function_field_linear_threshold
#print axioms function_field_linear_threshold
#check function_field_real_slope
#print axioms function_field_real_slope

#print LinearThreshold
#print projectiveThreshold
#print IsTime
#print speed
#print fracNorm
#print NormCover
#print coveringNumber
#print relationCost
#print markCost
#print kernelCost
#print denominator
#print explicitDenominator
#print explicitSlope
