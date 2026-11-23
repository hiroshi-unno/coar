; ModuleID = 'three_threads_counter_true.c'
source_filename = "three_threads_counter_true.c"
target datalayout = "e-m:e-p:32:32-p270:32:32-p271:32:32-p272:64:64-i128:128-f64:32:64-f80:32-n8:16:32-S128"
target triple = "i386-pc-linux-gnu"

%struct.anon = type { i16, i16 }

@x = dso_local global i32 0, align 4, !dbg !0
@m = dso_local global { { i32, i32, i32, i32, i32, { %struct.anon } } } zeroinitializer, align 4, !dbg !5

; Function Attrs: noinline nounwind uwtable
define dso_local ptr @inc(ptr noundef %0) #0 !dbg !54 {
  %2 = alloca ptr, align 4
  store ptr %0, ptr %2, align 4
    #dbg_declare(ptr %2, !59, !DIExpression(), !60)
  %3 = call i32 @pthread_mutex_lock(ptr noundef @m) #3, !dbg !61
  %4 = load i32, ptr @x, align 4, !dbg !62
  %5 = add nsw i32 %4, 1, !dbg !63
  store i32 %5, ptr @x, align 4, !dbg !64
  %6 = call i32 @pthread_mutex_unlock(ptr noundef @m) #3, !dbg !65
  ret ptr null, !dbg !66
}

; Function Attrs: nounwind
declare i32 @pthread_mutex_lock(ptr noundef) #1

; Function Attrs: nounwind
declare i32 @pthread_mutex_unlock(ptr noundef) #1

; Function Attrs: noinline nounwind uwtable
define dso_local i32 @main() #0 !dbg !67 {
  %1 = alloca i32, align 4
  %2 = alloca [3 x i32], align 4
  store i32 0, ptr %1, align 4
    #dbg_declare(ptr %2, !70, !DIExpression(), !76)
  %3 = getelementptr inbounds [3 x i32], ptr %2, i32 0, i32 0, !dbg !77
  %4 = call i32 @pthread_create(ptr noundef %3, ptr noundef null, ptr noundef @inc, ptr noundef null) #3, !dbg !78
  %5 = getelementptr inbounds [3 x i32], ptr %2, i32 0, i32 1, !dbg !79
  %6 = call i32 @pthread_create(ptr noundef %5, ptr noundef null, ptr noundef @inc, ptr noundef null) #3, !dbg !80
  %7 = getelementptr inbounds [3 x i32], ptr %2, i32 0, i32 2, !dbg !81
  %8 = call i32 @pthread_create(ptr noundef %7, ptr noundef null, ptr noundef @inc, ptr noundef null) #3, !dbg !82
  %9 = getelementptr inbounds [3 x i32], ptr %2, i32 0, i32 0, !dbg !83
  %10 = load i32, ptr %9, align 4, !dbg !83
  %11 = call i32 @pthread_join(i32 noundef %10, ptr noundef null), !dbg !84
  %12 = getelementptr inbounds [3 x i32], ptr %2, i32 0, i32 1, !dbg !85
  %13 = load i32, ptr %12, align 4, !dbg !85
  %14 = call i32 @pthread_join(i32 noundef %13, ptr noundef null), !dbg !86
  %15 = getelementptr inbounds [3 x i32], ptr %2, i32 0, i32 2, !dbg !87
  %16 = load i32, ptr %15, align 4, !dbg !87
  %17 = call i32 @pthread_join(i32 noundef %16, ptr noundef null), !dbg !88
  %18 = load i32, ptr @x, align 4, !dbg !89
  %19 = icmp ne i32 %18, 3, !dbg !91
  br i1 %19, label %20, label %21, !dbg !92

20:                                               ; preds = %0
  call void @reach_error(), !dbg !93
  br label %21, !dbg !93

21:                                               ; preds = %20, %0
  ret i32 0, !dbg !94
}

; Function Attrs: nounwind
declare i32 @pthread_create(ptr noundef, ptr noundef, ptr noundef, ptr noundef) #1

declare i32 @pthread_join(i32 noundef, ptr noundef) #2

declare void @reach_error() #2

attributes #0 = { noinline nounwind uwtable "frame-pointer"="all" "min-legal-vector-width"="0" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #1 = { nounwind "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #2 = { "frame-pointer"="all" "no-trapping-math"="true" "stack-protector-buffer-size"="8" "target-cpu"="i686" "target-features"="+cmov,+cx8,+x87" "tune-cpu"="generic" }
attributes #3 = { nounwind }

!llvm.dbg.cu = !{!2}
!llvm.module.flags = !{!45, !46, !47, !48, !49, !50, !51, !52}
!llvm.ident = !{!53}

!0 = !DIGlobalVariableExpression(var: !1, expr: !DIExpression())
!1 = distinct !DIGlobalVariable(name: "x", scope: !2, file: !3, line: 4, type: !16, isLocal: false, isDefinition: true)
!2 = distinct !DICompileUnit(language: DW_LANG_C11, file: !3, producer: "Ubuntu clang version 19.1.7 (6ubuntu3)", isOptimized: false, runtimeVersion: 0, emissionKind: FullDebug, globals: !4, splitDebugInlining: false, nameTableKind: None)
!3 = !DIFile(filename: "three_threads_counter_true.c", directory: "/w/benchmarks/C/concurrency", checksumkind: CSK_MD5, checksum: "88c05372e8e77a77e1745e902082d214")
!4 = !{!0, !5}
!5 = !DIGlobalVariableExpression(var: !6, expr: !DIExpression())
!6 = distinct !DIGlobalVariable(name: "m", scope: !2, file: !3, line: 5, type: !7, isLocal: false, isDefinition: true)
!7 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_mutex_t", file: !8, line: 72, baseType: !9)
!8 = !DIFile(filename: "/usr/include/bits/pthreadtypes.h", directory: "", checksumkind: CSK_MD5, checksum: "8e06fe5d0f3f3d4ee6a7a8929dd2b809")
!9 = distinct !DICompositeType(tag: DW_TAG_union_type, file: !8, line: 67, size: 192, elements: !10)
!10 = !{!11, !38, !43}
!11 = !DIDerivedType(tag: DW_TAG_member, name: "__data", scope: !9, file: !8, line: 69, baseType: !12, size: 192)
!12 = distinct !DICompositeType(tag: DW_TAG_structure_type, name: "__pthread_mutex_s", file: !13, line: 22, size: 192, elements: !14)
!13 = !DIFile(filename: "/usr/include/bits/struct_mutex.h", directory: "", checksumkind: CSK_MD5, checksum: "dd3989155840df74989f662ad537bbcc")
!14 = !{!15, !17, !19, !20, !21, !22}
!15 = !DIDerivedType(tag: DW_TAG_member, name: "__lock", scope: !12, file: !13, line: 24, baseType: !16, size: 32)
!16 = !DIBasicType(name: "int", size: 32, encoding: DW_ATE_signed)
!17 = !DIDerivedType(tag: DW_TAG_member, name: "__count", scope: !12, file: !13, line: 25, baseType: !18, size: 32, offset: 32)
!18 = !DIBasicType(name: "unsigned int", size: 32, encoding: DW_ATE_unsigned)
!19 = !DIDerivedType(tag: DW_TAG_member, name: "__owner", scope: !12, file: !13, line: 26, baseType: !16, size: 32, offset: 64)
!20 = !DIDerivedType(tag: DW_TAG_member, name: "__kind", scope: !12, file: !13, line: 32, baseType: !16, size: 32, offset: 96)
!21 = !DIDerivedType(tag: DW_TAG_member, name: "__nusers", scope: !12, file: !13, line: 39, baseType: !18, size: 32, offset: 128)
!22 = !DIDerivedType(tag: DW_TAG_member, scope: !12, file: !13, line: 40, baseType: !23, size: 32, offset: 160)
!23 = distinct !DICompositeType(tag: DW_TAG_union_type, scope: !12, file: !13, line: 40, size: 32, elements: !24)
!24 = !{!25, !31}
!25 = !DIDerivedType(tag: DW_TAG_member, name: "__elision_data", scope: !23, file: !13, line: 48, baseType: !26, size: 32)
!26 = distinct !DICompositeType(tag: DW_TAG_structure_type, scope: !23, file: !13, line: 42, size: 32, elements: !27)
!27 = !{!28, !30}
!28 = !DIDerivedType(tag: DW_TAG_member, name: "__espins", scope: !26, file: !13, line: 44, baseType: !29, size: 16)
!29 = !DIBasicType(name: "short", size: 16, encoding: DW_ATE_signed)
!30 = !DIDerivedType(tag: DW_TAG_member, name: "__eelision", scope: !26, file: !13, line: 45, baseType: !29, size: 16, offset: 16)
!31 = !DIDerivedType(tag: DW_TAG_member, name: "__list", scope: !23, file: !13, line: 49, baseType: !32, size: 32)
!32 = !DIDerivedType(tag: DW_TAG_typedef, name: "__pthread_slist_t", file: !33, line: 60, baseType: !34)
!33 = !DIFile(filename: "/usr/include/bits/thread-shared-types.h", directory: "", checksumkind: CSK_MD5, checksum: "4de73b5923ab08445dd348713aeb0a37")
!34 = distinct !DICompositeType(tag: DW_TAG_structure_type, name: "__pthread_internal_slist", file: !33, line: 57, size: 32, elements: !35)
!35 = !{!36}
!36 = !DIDerivedType(tag: DW_TAG_member, name: "__next", scope: !34, file: !33, line: 59, baseType: !37, size: 32)
!37 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: !34, size: 32)
!38 = !DIDerivedType(tag: DW_TAG_member, name: "__size", scope: !9, file: !8, line: 70, baseType: !39, size: 192)
!39 = !DICompositeType(tag: DW_TAG_array_type, baseType: !40, size: 192, elements: !41)
!40 = !DIBasicType(name: "char", size: 8, encoding: DW_ATE_signed_char)
!41 = !{!42}
!42 = !DISubrange(count: 24)
!43 = !DIDerivedType(tag: DW_TAG_member, name: "__align", scope: !9, file: !8, line: 71, baseType: !44, size: 32)
!44 = !DIBasicType(name: "long", size: 32, encoding: DW_ATE_signed)
!45 = !{i32 1, !"NumRegisterParameters", i32 0}
!46 = !{i32 7, !"Dwarf Version", i32 5}
!47 = !{i32 2, !"Debug Info Version", i32 3}
!48 = !{i32 1, !"wchar_size", i32 4}
!49 = !{i32 8, !"PIC Level", i32 2}
!50 = !{i32 7, !"PIE Level", i32 2}
!51 = !{i32 7, !"uwtable", i32 2}
!52 = !{i32 7, !"frame-pointer", i32 2}
!53 = !{!"Ubuntu clang version 19.1.7 (6ubuntu3)"}
!54 = distinct !DISubprogram(name: "inc", scope: !3, file: !3, line: 6, type: !55, scopeLine: 6, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !58)
!55 = !DISubroutineType(types: !56)
!56 = !{!57, !57}
!57 = !DIDerivedType(tag: DW_TAG_pointer_type, baseType: null, size: 32)
!58 = !{}
!59 = !DILocalVariable(name: "a", arg: 1, scope: !54, file: !3, line: 6, type: !57)
!60 = !DILocation(line: 6, column: 17, scope: !54)
!61 = !DILocation(line: 7, column: 3, scope: !54)
!62 = !DILocation(line: 8, column: 7, scope: !54)
!63 = !DILocation(line: 8, column: 9, scope: !54)
!64 = !DILocation(line: 8, column: 5, scope: !54)
!65 = !DILocation(line: 9, column: 3, scope: !54)
!66 = !DILocation(line: 10, column: 3, scope: !54)
!67 = distinct !DISubprogram(name: "main", scope: !3, file: !3, line: 12, type: !68, scopeLine: 12, flags: DIFlagPrototyped, spFlags: DISPFlagDefinition, unit: !2, retainedNodes: !58)
!68 = !DISubroutineType(types: !69)
!69 = !{!16}
!70 = !DILocalVariable(name: "t", scope: !67, file: !3, line: 13, type: !71)
!71 = !DICompositeType(tag: DW_TAG_array_type, baseType: !72, size: 96, elements: !74)
!72 = !DIDerivedType(tag: DW_TAG_typedef, name: "pthread_t", file: !8, line: 27, baseType: !73)
!73 = !DIBasicType(name: "unsigned long", size: 32, encoding: DW_ATE_unsigned)
!74 = !{!75}
!75 = !DISubrange(count: 3)
!76 = !DILocation(line: 13, column: 13, scope: !67)
!77 = !DILocation(line: 14, column: 19, scope: !67)
!78 = !DILocation(line: 14, column: 3, scope: !67)
!79 = !DILocation(line: 15, column: 19, scope: !67)
!80 = !DILocation(line: 15, column: 3, scope: !67)
!81 = !DILocation(line: 16, column: 19, scope: !67)
!82 = !DILocation(line: 16, column: 3, scope: !67)
!83 = !DILocation(line: 17, column: 16, scope: !67)
!84 = !DILocation(line: 17, column: 3, scope: !67)
!85 = !DILocation(line: 18, column: 16, scope: !67)
!86 = !DILocation(line: 18, column: 3, scope: !67)
!87 = !DILocation(line: 19, column: 16, scope: !67)
!88 = !DILocation(line: 19, column: 3, scope: !67)
!89 = !DILocation(line: 20, column: 7, scope: !90)
!90 = distinct !DILexicalBlock(scope: !67, file: !3, line: 20, column: 7)
!91 = !DILocation(line: 20, column: 9, scope: !90)
!92 = !DILocation(line: 20, column: 7, scope: !67)
!93 = !DILocation(line: 20, column: 15, scope: !90)
!94 = !DILocation(line: 21, column: 3, scope: !67)
